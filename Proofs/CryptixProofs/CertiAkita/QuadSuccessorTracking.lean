import CryptixProofs.CertiAkita.QuadSuccessorSampling

/-!
# Eliminating the prefix-alignment event for a single payload

A fixed interpretation supplies a single flat vector per profile
and compressed row. Injectivity of the relevant parts of the framed
query gives the interpretation and prefix at every visited address.
The label need not be selected before measuring the prover.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open scoped Classical

open Qrom (Prover probability xor)
open Nibble (Tracked View Mark Clear value sample)

abbrev Register := Profile → Row → Array F

def table (R : Register) (h : Header) :=
  errors h.profile (R h.profile h.row)

structure Visit where
  h : Header
  xs : List E
  live : xs.length < dimension h.profile

def Visit.atKey (t : Visit) := address t.h t.xs t.live

def Visit.view (R : Register) (t : Visit) : View :=
  ⟨dimension t.h.profile,table R t.h,t.xs.map model⟩

theorem Visit.unique (R : Register) {t u : Visit} (eq : t.atKey = u.atKey) :
    t.view R = u.view R := by
  obtain ⟨shape,row,point⟩ := address_inj eq
  let f := fun (a : Profile) (r : Row) (xs : List E) =>
    View.mk (dimension a) (errors a (R a r)) (xs.map model)
  change f t.h.profile t.h.row t.xs = f u.h.profile u.h.row u.xs
  rw [shape,row,point]

def viewAt (R : Register) (q : Space) : View :=
  if h : ∃ t : Visit, t.atKey = q then (Classical.choose h).view R
  else ⟨0,fun _ _ => 0,[]⟩

theorem lookup (R : Register) (h : Header) (xs : List L) (live : xs.length < dimension h.profile) :
    viewAt R (key h xs) = ⟨dimension h.profile,table R h,xs⟩ := by
  let t : Visit := ⟨h,xs.map QuadField.equiv.symm,by simpa using live⟩
  have eq : key h xs = t.atKey := by
    rw [key,label,dite_eq_left t.live]
    rfl
  have hit : ∃ u : Visit, u.atKey = t.atKey := ⟨t,rfl⟩
  rw [eq,viewAt,dite_eq_left hit,Visit.unique R (Classical.choose_spec hit)]
  simp only [Visit.view,t,List.map_map,show model ∘ QuadField.equiv.symm = id from rfl,List.map_id]

theorem tracked (R : Register) (h : Header) (H : Hash) (n : ℕ) (xs : List L)
    (room : xs.length + n ≤ dimension h.profile) :
    Tracked (viewAt R) (key h) H (table R h) n xs := by
  induction n generalizing xs with
  | zero => trivial
  | succ n ih =>
    rw [Tracked]
    refine ⟨lookup R h xs (by omega),?_⟩
    split
    · trivial
    · exact ih _ (by simp;omega)

def ZeroTest (a : Profile) (u : Array F) (pt : List E) :=
  ∀ j, value (errors a u) j (pt.map model) = 0

def FalseZero (R : Register) (h : Header) (H : Hash) : Prop :=
  ¬Clear (table R h) ∧ ∃ pt, collect (oracle H h) (dimension h.profile) [] = some pt ∧
    ZeroTest h.profile (R h.profile h.row) pt

def program (h : Header) := sample (key h) (dimension h.profile) []

theorem marked (R : Register) (h : Header) (H : Hash) (bad : FalseZero R h H) :
    ∃ q d, (q,d) ∈ OracleReplay.trace H (program h) ∧ Mark (viewAt R q) d := by
  obtain ⟨wrong,pt,run,zero⟩ := bad
  have draws := sampling h H (dimension h.profile) []
  rw [run,Option.map_some] at draws
  exact Nibble.locate (key h) H (viewAt R) (table R h) _ [] (pt.map model)
    (Nat.zero_add _) (tracked R h H _ [] (by simp)) ((Nibble.live_iff _).mpr wrong) draws zero

set_option exponentiation.threshold 512

theorem fixed_bound {W : Type} [Fintype W] (R : Register) (select : W → Header)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w => FalseZero R (select w)) ≤ Nibble.Probes.price Q := by
  have bound := Qrom.trace_bound (fun w => program (select w)) (fun q => Mark (viewAt R q))
    (fun _ => Nibble.rate _) (by positivity) C xor (QuadLane.addr default 0)
    Digest64.zero Qrom.xor_blank Q 27 _
    (fun w => (Nibble.cost ..).mono (profile_width (select w).profile).2.1)
    (fun w => marked R (select w))
  rw [Qrom.digest_card] at bound
  simpa only [Nibble.Probes.price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*27 = 54 by norm_num]
    using bound

end Cryptix.CertiAkita.QuadSuccessor.Radix16
