import CryptixProofs.CertiAkita.CoordinateAdaptiveAverage
import CryptixProofs.CertiAkita.CoordinateTapeHonest
import CryptixProofs.CertiAkita.PairedHonest

/-!
# Honest paired responses with the full adaptive readout

The actual honest paired ticket admits the sender that returns the
source blocks and the packed response for each seed. The recorded
history selects the exact grid branch for every seed. This is the
interactive row experiment, without a search for a work nonce.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive

open Fp128 OuterAir
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle.Program

def send (s : Setup) (g : Grid) (c : Seed) : Reply :=
  (CommitBinding.blocks s g,Track.send g c)

theorem same (s : Setup) (g : Grid) (c : Seed) : mismatch (send s g ∘ probe c) = none :=
  equal_inputs.mpr fun _ => rfl

theorem original (s : Setup) (g : Grid) (c : Seed) :
    extract s c (send s g ∘ probe c) = some (.inl g) := by
  rw [extract,same]
  change (Track.recover c (Track.send g ∘ probe c)).map Sum.inl = _
  rw [Track.original,Option.map_some]

theorem perfect (s : Setup) (t : Paired.Ticket) (g : Grid)
    (ok : ∀ c, check s t c (send s g c)) :
    let U := Strategy.deterministic (send s g)
    oneShot s t U initial = 1 ∧ advantage s t U initial = 0 ∧
    recode s t U initial = 0 ∧ matrix s t U initial = 0 ∧ opens s t U initial = 1 ∧
    avg (fun c => U.event (check s t) (probe c) initial
      (fun z => extract s c z = some (.inl g))) = 1 := by
  intro U
  have every (c : Seed) :
      U.event (check s t) (probe c) initial (Opened s t c) = 1 := by
    have agree := same s g c
    have checks := fun i => ok (probe c i)
    have complete := Track.fork _ _ _ (compatible agree checks)
    exact Strategy.honest_event _ _ _ checks _ initial_norm _
      ⟨agree,g,Track.original g c,complete.opened (Track.original g c)⟩
  have opened : opens s t U initial = 1 :=
    (congrArg avg (funext every)).trans (avg_const _)
  have good (c : Seed) : U.event (check s t) (probe c) initial
      (fun z => extract s c z = some (.inl g)) = 1 :=
    Strategy.honest_event _ _ _ (fun i => ok (probe c i)) _ initial_norm _ (original s g c)
  obtain ⟨_,_,_,r,m,both⟩ := probabilities s t U initial initial_norm
  refine ⟨?_,common_basis s t U initial (fun _ _ => rfl),?_,?_,opened,
    (congrArg avg (funext good)).trans (avg_const _)⟩
  · simp only [oneShot,U,Strategy.accept_deterministic _ _ _ _ (ok _),initial_norm,avg_const]
  · linarith only [opened,r,m,both]
  · linarith only [opened,r,m,both]

theorem honest {s : Setup} (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
    {ctx : OuterGkr.Context} {pre : ByteArray} (nonce : OuterGkr.V2.Nonce)
    (run : requestWith H ctx (commit s g) pre = some r)
    (correct : r.value = eval r.point (packed 9 (asTrace g))) :
    let p : QuadraticRoot.Point := ⟨r.point,request_length run⟩
    let t := (Paired.honestStatement s g r p,nonce)
    let U := Strategy.deterministic (send s g)
    oneShot s t U initial = 1 ∧ advantage s t U initial = 0 ∧
      recode s t U initial = 0 ∧ matrix s t U initial = 0 ∧ opens s t U initial = 1 ∧
      avg (fun c => U.event (check s t) (probe c) initial
        (fun z => extract s c z = some (.inl g))) = 1 :=
  perfect _ _ _ (fun c => FirstFold.honest_rows g run correct (sample c) (sample_valid c))

end Cryptix.CertiAkita.Quantum.Track.Adaptive
