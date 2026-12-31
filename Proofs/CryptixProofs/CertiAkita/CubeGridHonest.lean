import CryptixProofs.CertiAkita.CubeExtraction
import CryptixProofs.CertiAkita.CubeGridFresh
import CryptixProofs.CertiAkita.CoordinateAdaptiveHonest

/-!
# Honest joint extraction from the recorded recursive tape

Every fresh tape returns the exact source grid. For an honest ticket
the probability of joint extraction is exactly the probability that
all eight direct replacement words differ from the anchor words.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Fp128 OuterAir
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle.Program
open scoped Classical

attribute [local irreducible] tape Fresh Strategy.mass Strategy.event Strategy.oneReadout
  Coordinate.opening? QuadraticResponse.response

theorem original (s : Setup) (g : Grid) (c : Seed) (u : Coins axes) (fresh : Fresh axes c u) :
    extract s c u (Adaptive.send s g ∘ tape c u) = some (.inl g) := by
  let z := Adaptive.send s g ∘ tape c u
  have agree : mismatch (project z) = none := equal_inputs.mpr fun _ => rfl
  let bs := Vector.ofFn fun i => sample (tape c u (pick i))
  have eq : draws c u z = Coordinate.transcripts g bs := by
    unfold draws Coordinate.transcripts
    apply congrArg Vector.ofFn
    funext i
    rw [show bs.get i = sample (tape c u (pick i)) from get_ofFn _ i]
    rfl
  have read : recover c u z = some g := by
    have first : (z 0).2 = Track.send g c := congrArg (Track.send g) (anchor c u)
    rw [recover,eq,first]
    refine Coordinate.honest (a := sample c) g bs (sample_valid c) ?_ ?_
    · intro i
      rw [show bs.get i = sample (tape c u (pick i)) from get_ofFn _ i]
      exact sample_valid _ _
    · intro i j
      rw [show bs.get i = sample (tape c u (pick i)) from get_ofFn _ i]
      exact varies c u fresh i j
  change extract s c u z = _
  rw [extract,ite_eq_left fresh,agree,read]
  rfl

theorem basis_zero {S : Type} [Fintype S] (s : Setup) (t : Paired.Ticket)
    (U : Strategy S Seed Reply) (x : State S) (same : ∀ c d, U.act c = U.act d) :
    advantage s t U x = 0 := by
  have eq : readGame s t U x false = readGame s t U x true := by
    unfold readGame
    refine congrArg avg (funext fun c => congrArg avg (funext fun u => ?_))
    simp only [U.common_basis_equal (check s t) (tape c u) x same]
  rw [advantage,eq,sub_self,abs_zero]

theorem perfect (s : Setup) (t : Paired.Ticket) (g : Grid)
    (ok : ∀ c, check s t c (Adaptive.send s g c)) :
    let U := Strategy.deterministic (Adaptive.send s g)
    oneShot s t U initial = 1 ∧ advantage s t U initial = 0 ∧
    matrix s t U initial = 0 ∧ recode s t U initial = 0 ∧
    opens s t U initial = (1 - 1/2^128)^8 := by
  intro U
  have valid (c : Seed) (u : Coins axes) := fun j => ok (tape c u j)
  have full (c : Seed) (u : Coins axes) : U.mass (check s t) (tape c u) initial = 1 :=
    (U.event_eq_mass _ _ _ (fun _ => True) (fun _ _ => trivial)).symm.trans
      (Strategy.honest_event _ _ _ (valid c u) initial initial_norm _ trivial)
  have exactMass : recorded s t U initial = (1 - 1/2^128)^8 := by
    simp only [recorded,full,fresh_probability]
  have opened : opens s t U initial = (1 - 1/2^128)^8 := by
    rw [←fresh_probability,opens,report]
    refine congrArg avg (funext fun c => congrArg avg (funext fun u => ?_))
    by_cases f : Fresh axes c u
    · simp only [ite_eq_left f]
      apply Strategy.honest_event _ _ _ (valid c u) initial initial_norm
      rcases outcome f (valid c u) with hit|bad|conflict
      · exact hit
      · cases (original s g c u f).symm.trans (bad.failed f)
      · obtain ⟨w,read,_⟩ := conflict.selected f
        cases Option.some.inj ((original s g c u f).symm.trans read)
    · simp only [ite_eq_right f]
  rw [recorded_split,opened] at exactMass
  obtain ⟨_,r,m,_⟩ := grid_bounds s t U initial
  exact ⟨(Adaptive.perfect s t g ok).1,basis_zero _ _ _ _ (fun _ _ => rfl),
    by linarith only [r,m,exactMass],by linarith only [r,m,exactMass],opened⟩

theorem honest {s : Setup} (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
    {ctx : OuterGkr.Context} {pre : ByteArray} (nonce : OuterGkr.V2.Nonce)
    (run : requestWith H ctx (commit s g) pre = some r)
    (correct : r.value = eval r.point (packed 9 (asTrace g))) :
    let p : QuadraticRoot.Point := ⟨r.point,request_length run⟩
    let t := (Paired.honestStatement s g r p,nonce)
    let U := Strategy.deterministic (Adaptive.send s g)
    oneShot s t U initial = 1 ∧ advantage s t U initial = 0 ∧
    matrix s t U initial = 0 ∧ recode s t U initial = 0 ∧
    opens s t U initial = (1 - 1/2^128)^8 :=
  perfect _ _ g (fun c => FirstFold.honest_rows g run correct (sample c) (sample_valid c))

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
