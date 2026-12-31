import Cryptix.CertiAkita.FirstFoldCanonical
import Cryptix.CertiAkita.QuadraticResponseSmall
import CryptixProofs.CertiAkita.FirstFoldRows
import CryptixProofs.CertiAkita.AirWorkHonest

/-!
# Canonical direct fold acceptance and completeness

The verifier does not receive the original grid. Acceptance gives
algebraic rows on the actual, bounded, transmitted response and the
derived request. No knowledge or binding hypothesis is used here.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128 OuterGkr
open Fp128.QuadraticRoot (Point Rows)
open Fp128.QuadraticResponse (Bounded Challenges polys response_bound)

variable {H : Oracle 9} {G : Coins} {s : Setup} {cm : Commitment} {ctx : Context}
  {pre : ByteArray} {r : Request} {b : ByteArray}

def Equations (s : Setup) (cm : Commitment) (r : Request) (p : Point)
    (o : Opening) (c : Challenges) :=
  Bounded o.z ∧ Rows (Poly.read s.get) cm r (QuadraticRoot.encode o.msg)
    (polys c) p (slices o.inputs) (QuadraticRoot.digits o.partials) (zCols o.z)

theorem at_request (run : requestWith H ctx cm pre = some r) (o : Opening) :
    checkWith G s cm r o = true ↔
      let p : Point := ⟨r.point,request_length run⟩
      Equations s cm r p o (draws G cm r p o.msg) := by
  let p : Point := ⟨r.point,request_length run⟩
  have point := (Point.ofCoords_iff r.point p).mpr rfl
  rw [checkWith,point]
  exact rows_iff ..

def Canonical (H : Oracle 9) (G : Coins) (s : Setup) (ctx : Context)
    (cm : Commitment) (b : ByteArray) :=
  b.size < 100000 ∧ ∃ (t : Packet) (o : Opening) (req : Request) (p : Point),
    b = frame t.encode o ∧ parse? 9 (air b) = some t ∧
    decode? (opening b) = some o ∧ requestWith H ctx cm (air b) = some req ∧
    req.point = p.coords ∧ Equations s cm req p o (draws G cm req p o.msg)

theorem accepted (ok : verifyWith H G s ctx cm b = true) :
    Canonical H G s ctx cm b := by
  obtain ⟨hdr,passed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨req,run,ok⟩ := (verify_iff ..).mp passed
  obtain ⟨o,read,rows⟩ := Option.any_eq_true _ _ |>.mp ok
  obtain ⟨_,_,t,_,parsed,_⟩ := request_shape run
  have eq := ((parse_iff ..).mp parsed).2.2.2.2
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hdr).1,t,o,req,
    ⟨req.point,request_length run⟩,(split_frame b hdr o read).trans
      (congrArg (fun pre => frame pre o) eq),parsed,read,run,rfl,
        (at_request run o).mp rows⟩

theorem accepts (b : ByteArray) (ok : verify b = true) :
    ∃ s, setup? seed = some s ∧
      Canonical Work.challenge blake s Example.context Example.commitment b := by
  unfold verify at ok
  split at ok
  · contradiction
  obtain ⟨s,hs,yes⟩ := Option.any_eq_true _ _ |>.mp ok
  exact ⟨s,hs,accepted yes⟩

theorem honest_rows (g : Grid) (run : requestWith H ctx (commit s g) pre = some r)
    (correct : r.value = eval r.point (packed 9 (asTrace g)))
    (c : Challenges) (valid : ∀ i, Sparse.Valid (c.get i)) :
    let p : Point := ⟨r.point,request_length run⟩
    let o : Opening := ⟨QuadraticRoot.opening s g p,CommitBinding.blocks s g,
      QuadraticRoot.partials g p,QuadraticResponse.response g c⟩
    checkRows s (commit s g) r p o c = true := by
  intro p o
  have he : slices (CommitBinding.blocks s g) = QuadraticRoot.slices s g := by
    funext i
    rw [slices,CommitBinding.blocks,get_ofFn]
    rfl
  have test := (QuadraticRoot.request_iff run s g
    (QuadraticRoot.encode (QuadraticRoot.opening s g p))).mpr ⟨correct,rfl⟩
  apply (rows_iff ..).mpr
  refine ⟨response_bound g c valid,?_⟩
  dsimp only [o]
  rw [he]
  exact (QuadraticRoot.request_rows_iff s g run _ (polys c)).mp test

theorem open_passes (g : Grid) (run : requestWith H ctx (commit s g) pre = some r)
    (correct : r.value = eval r.point (packed 9 (asTrace g))) :
    let p : Point := ⟨r.point,request_length run⟩
    let o := openAt G s g (commit s g) r p
    Bounded o.z ∧ checkWith G s (commit s g) r o = true := by
  intro p o
  let msg := QuadraticRoot.opening s g p
  have hc := valid G (commit s g) r p msg
  refine ⟨response_bound g _ hc,(at_request run o).mpr ?_⟩
  exact (rows_iff ..).mp (honest_rows g run correct _ hc)

/-- The size gate applies to honest proofs as well. A successful raw
generation and packet construction suffice, without a verifier premise. -/
theorem finish_checked {tries : ℕ} {g : Grid}
    (gen : Work.generate? 9 tries ctx (commit s g) (asTrace g) = some (pre,r))
    (done : finish? s (commit s g) g pre r = some b) :
    verifyWith Work.challenge blake s ctx (commit s g) b = true := by
  obtain ⟨run,width,len,value⟩ := Work.generate_checked gen
  let p : Point := ⟨r.point,len⟩
  let o := openAt blake s g (commit s g) r p
  have pt := (Point.ofCoords_iff r.point p).mpr rfl
  rw [finish?,pt] at done
  change (if (frame pre o).size < 100000 then some (frame pre o) else none) = some b at done
  obtain ⟨small,eq⟩ := Option.ite_none_right_eq_some.mp done
  obtain ⟨hp,ho,hh⟩ := pieces pre width o
  obtain ⟨bound,passed⟩ := open_passes (G := blake) g run value
  rw [← Option.some.inj eq,verifyWith,Bool.and_eq_true,admitted,hp,ho,hh]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,beq_iff_eq.mpr rfl⟩,
    (verify_iff ..).mpr ⟨r,run,(Option.any_eq_true ..).mpr ⟨o,parse_encode o bound,passed⟩⟩⟩

end Cryptix.CertiAkita.OuterAir.FirstFold
