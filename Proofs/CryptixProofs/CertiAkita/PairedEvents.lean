import CryptixProofs.CertiAkita.PairedRate
import CryptixProofs.CertiAkita.AirWorkSecurity
import CryptixProofs.CertiAkita.JointBounds
import CryptixProofs.CertiAkita.VectorOracle

/-!
# From an accepted paired proof to the actual recorded events

Fix the reference table, context and setup before sampling either
oracle. Neither the proof bytes nor the requested evaluation point is
fixed. All algebraic checks below are on the decoded data. The final
ticket is determined by the AIR oracle and the measured output alone.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)
open Fp128.QuadraticRoot (Point)
open FirstFold (Setup BindingResidual)
open scoped Classical

private def ticketBytes (t : Ticket) (i : Fin 17701) : Fin 256 :=
  ((input (t,0))[i.val]?.getD 0).toFin

private theorem ticketBytes_inj : Function.Injective ticketBytes := by
  intro a b eq
  have h : input (a,0) = input (b,0) := by
    apply ByteArray.ext_getElem ((input_size _).trans (input_size _).symm)
    intro i hi hj
    have ok := Nat.lt_of_lt_of_eq hi (input_size _)
    have z := congrArg UInt8.ofFin (congrFun eq ⟨i,ok⟩)
    simp only [ticketBytes,getElem?_pos (input (a,0)) i hi,getElem?_pos (input (b,0)) i hj,
      Option.getD_some,UInt8.ofFin_toFin] at z
    exact z
  exact (Prod.mk.inj (input_injective h)).1

instance ticketFinite : Fintype Ticket := Fintype.ofInjective ticketBytes ticketBytes_inj

def emptyTicket : Ticket :=
  (⟨Vector.replicate 16 0,.zero,⟨List.replicate 14 0, by simp⟩,0,
    Vector.replicate 16 0, Vector.replicate 512 0⟩,V2.zeroNonce)

def selected (H : Oracle 9) (ctx : Context) (cm : Commitment) (b : ByteArray) : Ticket :=
  (do
    let o ← decode? b
    let r ← requestWith H ctx cm o.pre
    let p ← Point.ofCoords? r.point
    return ticket cm r p o).getD emptyTicket

def airBytes (b : ByteArray) := ((decode? b).map Proof.pre).getD .empty

variable {H : Oracle 9} {G : Coins} {ctx : Context} {cm : Commitment} {b : ByteArray}
  {s : Setup} {g : Grid} {p : Point} {r : Request} {o : Proof}

theorem selected_eq (read : decode? b = some o)
    (run : requestWith H ctx cm o.pre = some r) (pt : r.point = p.coords) :
    selected H ctx cm b = ticket cm r p o := by
  have eq := (Point.ofCoords_iff _ _).mpr pt
  simp only [selected,read,bind,Option.bind_some,run,eq,pure,Option.getD_some]

private theorem agrees (v : Fin 8 → Digest64) (o : FirstFold.Opening)
    (check : FirstFold.checkRows s cm r p o (batch v) = true)
    (z : o.z = QuadraticResponse.response g (batch v)) :
    Agrees (QuadraticRoot.partials g p) o.partials v := by
  obtain ⟨_,_,_,_,_,both,_⟩ := (FirstFold.rows_iff ..).mp check
  rw [z] at both
  intro side
  rw [FirstFold.fold_partials,FirstFold.fold_partials,
    ← QuadraticRoot.carrier_digits, ← both side]
  rfl

/-- The reference data must agree at the same query, for both responses.
This is consistency with a fixed table, not a general knowledge extractor. -/
def Consistent (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray)
    (H : Oracle 9) (G : Coins) : Prop :=
  ∃ (o : Proof) (r : Request) (p : Point),
    decode? b = some o ∧ requestWith H ctx (commit s g) o.pre = some r ∧ r.point = p.coords ∧
    o.first.inputs = CommitBinding.blocks s g ∧
    o.first.partials = QuadraticRoot.partials g p ∧
    o.first.msg = QuadraticRoot.opening s g p ∧
    r.value = eval r.point (packed 9 (asTrace g)) ∧
    Valid 9 ctx (commit s g) (asTrace g) o.pre ∧
    let h := answers G (ticket (commit s g) r p o)
    o.first.z = QuadraticResponse.response g (left h) ∧
    o.second = QuadraticResponse.response g (right h)

def Matrix (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray)
    (H : Oracle 9) (G : Coins) : Prop :=
  ∃ (o : Proof) (r : Request) (p : Point),
    decode? b = some o ∧ requestWith H ctx (commit s g) o.pre = some r ∧ r.point = p.coords ∧
    let h := answers G (ticket (commit s g) r p o)
    BindingResidual s g o.first (left h) ∨ BindingResidual s g (again o.first o.second) (right h)

def Exceptional (g : Grid) (x : Ticket) : Prop :=
  x.1.es ≠ expected g x ∧ ¬Separates (expected g x) x.1.es

def CollisionEvent (g : Grid) (x : Ticket) (G : Coins) := hit g x (answers G x)

theorem reduce (ok : verifyWith H G s ctx (commit s g) b = true)
    (bad : ¬Consistent s ctx g b H G) :
    Matrix s ctx g b H G ∨ Exceptional g (selected H ctx (commit s g) b) ∨
    CollisionEvent g (selected H ctx (commit s g) b) G ∨
    Miss 9 ctx (commit s g) (asTrace g) (airBytes b) H := by
  obtain ⟨o,r,p,read,run,pt,paid,pass₁,pass₂⟩ := (accepted_iff ..).mp ok
  let t := ticket (commit s g) r p o
  let h := answers G t
  rcases FirstFold.rows_binding s g r p o.first (left h) (valid _) pass₁ with issue|⟨xs,z⟩
  · exact Or.inl ⟨o,r,p,read,run,pt,Or.inl issue⟩
  rcases FirstFold.rows_binding s g r p (again o.first o.second) (right h)
      (valid _) pass₂ with issue|⟨_,w⟩
  · exact Or.inl ⟨o,r,p,read,run,pt,Or.inr issue⟩
  right
  rw [selected_eq read run pt]
  by_cases equal : o.first.partials = QuadraticRoot.partials g p
  · obtain ⟨_,_,_,msg,val,_⟩ := (FirstFold.rows_iff ..).mp pass₁
    rw [equal,QuadraticRoot.scalar_recomposed,← pt] at val
    have message : o.first.msg = QuadraticRoot.opening s g p := by
      rw [equal, ← QuadraticRoot.opening_payload] at msg
      exact Option.some.inj (((QuadraticRoot.decode_iff _ _).mpr rfl).symm.trans
        ((QuadraticRoot.decode_iff _ _).mpr msg))
    right; right
    have preEq : airBytes b = o.pre := by rw [airBytes,read]; rfl
    rw [preEq]
    exact ⟨fun property => bad ⟨o,r,p,read,run,pt,xs,equal,message,val,property,z,w⟩,
      r,run,val⟩
  · by_cases good : Separates (expected g t) t.1.es
    · exact Or.inr (Or.inl ⟨good,paid,
        agrees (fun i => h ⟨i.val,by omega⟩) o.first pass₁ z,
        agrees (fun i => h ⟨8+i.val,by omega⟩) (again o.first o.second) pass₂ w⟩)
    · exact Or.inl ⟨equal,good⟩

end Cryptix.CertiAkita.OuterAir.Paired
