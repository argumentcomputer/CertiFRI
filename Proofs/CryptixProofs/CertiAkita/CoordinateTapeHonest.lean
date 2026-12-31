import CryptixProofs.CertiAkita.CoordinateTapeAverage
import CryptixProofs.CertiAkita.FirstFold

/-!
# Exact recovery from honest fp128 responses

The deterministic strategy reads the deployed packed fold response
from the original grid. Every seed recovers that same grid. For a
correct AIR request the verifier accepts at every position, so the
opening probability is one and both remaining terms vanish.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track

open Fp128 OuterAir
open QuadraticResponse (Challenges Response)
open Cryptix.CertiFRI.Oracle.Program

def send (g : Grid) (c : Seed) : Response :=
  QuadraticResponse.response g (sample c)

def honestPrefix (s : FirstFold.Setup) (g : Grid) (r : Request)
    (p : QuadraticRoot.Point) : Prefix :=
  ⟨s,commit s g,r,p,QuadraticRoot.opening s g p,CommitBinding.blocks s g,
    QuadraticRoot.partials g p⟩

theorem original (g : Grid) (c : Seed) : recover c (send g ∘ probe c) = some g := by
  let bs : Vector Challenges 8 := Vector.ofFn fun i => sample (probe c i.succ)
  have eq : neighbors c (send g ∘ probe c) = Coordinate.transcripts g bs := by
    unfold neighbors Coordinate.transcripts
    apply congrArg Vector.ofFn
    funext i
    rw [show bs.get i = sample (probe c i.succ) from get_ofFn _ i]
    rfl
  rw [recover,eq]
  refine Coordinate.honest (a := sample c) g bs (sample_valid c) ?_ ?_
  · intro i
    rw [show bs.get i = sample (probe c i.succ) from get_ofFn _ i]
    exact sample_valid _ _
  · intro i j
    rw [show bs.get i = sample (probe c i.succ) from get_ofFn _ i]
    exact vary c i j

theorem honest_mass (pub : Prefix) (g : Grid) (c : Seed)
    (ok : ∀ i, check pub (probe c i) (send g (probe c i))) :
    openMass pub (Strategy.deterministic (send g)) initial c = 1 ∧
    (Strategy.deterministic (send g)).event (check pub) (probe c) initial
      (fun z => recover c z = some g) = 1 := by
  have h := fork pub c (send g ∘ probe c) ok
  have hit := original g c
  exact ⟨Strategy.honest_event _ _ _ ok _ initial_norm _
      ⟨g,hit,h.opened hit⟩,
    Strategy.honest_event _ _ _ ok _ initial_norm _ hit⟩

theorem perfect (pub : Prefix) (g : Grid) (yes : ∀ c, check pub c (send g c)) :
    let U := Strategy.deterministic (send g)
    oneShot pub U initial = 1 ∧ advantage pub U initial = 0 ∧
    recode pub U initial = 0 ∧ opens pub U initial = 1 ∧
    avg (fun c => U.event (check pub) (probe c) initial
      (fun z => recover c z = some g)) = 1 := by
  intro U
  have every := fun c => honest_mass pub g c (fun i => yes (probe c i))
  have opened : opens pub U initial = 1 :=
    (congrArg avg (funext fun c => (every c).1)).trans (avg_const _)
  have recoded : recode pub U initial = 0 := by
    obtain ⟨_,lo,hi⟩ := (bounds pub U initial initial_norm).2.1
    linarith only [lo,hi,opened]
  refine ⟨?_,common_basis pub U initial (fun _ _ => rfl),recoded,opened,?_⟩
  · simp only [oneShot,U,Strategy.accept_deterministic _ _ _ _ (yes _),initial_norm,avg_const]
  · exact (congrArg avg (funext fun c => (every c).2)).trans (avg_const _)

theorem honest {s : FirstFold.Setup} (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
    {ctx : OuterGkr.Context} {pre : ByteArray}
    (run : requestWith H ctx (commit s g) pre = some r)
    (correct : r.value = eval r.point (packed 9 (asTrace g))) :
    let p : QuadraticRoot.Point := ⟨r.point,request_length run⟩
    let pub := honestPrefix s g r p
    let U := Strategy.deterministic (send g)
    oneShot pub U initial = 1 ∧ advantage pub U initial = 0 ∧
      recode pub U initial = 0 ∧ opens pub U initial = 1 ∧
      avg (fun c => U.event (check pub) (probe c) initial
        (fun z => recover c z = some g)) = 1 :=
  perfect _ g (fun c => FirstFold.honest_rows g run correct (sample c) (sample_valid c))

end Cryptix.CertiAkita.Quantum.Track
