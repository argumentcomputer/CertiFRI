import CryptixProofs.CertiAkita.CoordinatePairExtraction
import CryptixProofs.CertiAkita.CoordinateAdaptiveHonest
import CryptixProofs.CertiAkita.HonestBound

/-!
# Exact honest mass on the independently resampled pair

The honest sender returns the same B inputs throughout. Every changed
word therefore recovers the original selected block, and the sole
loss is drawing the original word again.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair

open Fp128 OuterAir
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle.Program

attribute [local irreducible] Coordinate.block? Coordinate.recover QuadraticResponse.response

theorem original (s : Setup) (g : Grid) (i : Fin 8) (c : Seed) (a : Qrom.Word)
    (fresh : c i ≠ a) :
    let d := replace i c a
    select s i c d (Adaptive.send s g ∘ tape c d) = some (.inl ((Coordinate.original g).get i)) := by
  intro d
  have ne : c i ≠ d i := by rw [show d i = a from Function.update_self ..];exact fresh
  have good := apart i c a ne
  have hit : Coordinate.block? i (sample c) (sample d) (Track.send g c) (Track.send g d) =
      some ((Coordinate.original g).get i) :=
    (Coordinate.block_iff ..).mpr ⟨good,
      Coordinate.recover_honest g (sample_valid c i) (sample_valid d i) good⟩
  rw [select,ite_eq_right ne,ite_eq_left (by rfl)]
  change (Coordinate.block? i (sample c) (sample d) (Track.send g c)
    (Track.send g d)).map Sum.inl = _
  rw [hit,Option.map_some]

theorem perfect (s : Setup) (t : Paired.Ticket) (i : Fin 8) (g : Grid)
    (ok : ∀ c, check s t c (Adaptive.send s g c)) :
    let U := Strategy.deterministic (Adaptive.send s g)
    oneShot s t U initial = 1 ∧ advantage s t i U initial = 0 ∧
      matrix s t i U initial = 0 ∧ blocks s t i U initial = 1 - 1/2^128 := by
  intro U
  have valid (c d : Seed) := fun j => ok (tape c d j)
  have no (c d : Seed) :
      U.event (check s t) (tape c d) initial (Conflict s t i c d) = 0 :=
    Strategy.honest_excludes _ _ _ (valid c d) _ (fun h => h.2.1 rfl)
  have none : matrix s t i U initial = 0 := by
    simp only [matrix,pairAvg,no,avg_zero]
  have wins (c d : Seed) : U.mass (check s t) (tape c d) initial = 1 :=
    (U.event_eq_mass _ _ _ (fun _ => True) (fun _ _ => trivial)).symm.trans
      (Strategy.honest_event _ _ _ (valid c d) initial initial_norm _ trivial)
  have full : recorded s t i U initial = 1 := by
    simp only [recorded,pairAvg,wins,avg_const]
  have shot : oneShot s t U initial = 1 := (Adaptive.perfect s t g ok).1
  rw [recorded_split,split,duplicate_exact,shot,none,add_zero] at full
  exact ⟨shot,common_basis _ _ _ _ _ (fun _ _ => rfl),none,eq_sub_of_add_eq full⟩

theorem honest {s : Setup} (i : Fin 8) (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
    {ctx : OuterGkr.Context} {pre : ByteArray} (nonce : OuterGkr.V2.Nonce)
    (run : requestWith H ctx (commit s g) pre = some r)
    (correct : r.value = eval r.point (packed 9 (asTrace g))) :
    let p : QuadraticRoot.Point := ⟨r.point,request_length run⟩
    let t := (Paired.honestStatement s g r p,nonce)
    let U := Strategy.deterministic (Adaptive.send s g)
    oneShot s t U initial = 1 ∧ advantage s t i U initial = 0 ∧
      matrix s t i U initial = 0 ∧ blocks s t i U initial = 1 - 1/2^128 :=
  perfect _ _ i g (fun c => FirstFold.honest_rows g run correct (sample c) (sample_valid c))

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair
