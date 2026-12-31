import CryptixProofs.CertiAkita.BlindedJointKeyed
import CryptixProofs.CertiAkita.BlindedKeyedBytes
import CryptixProofs.CertiAkita.BlindedLeafProfile

/-!
# The first M22 tree with the prover's keyed leaf encoding

Every real row has the verifier's round-zero width. The opened rows
must be recoverable from the public report. Hidden rows can depend on
all prover coins. The simulator receives just its own report, samples
the disclosed salts and the hidden leaf digests, and builds all layers
with the observer's oracle. The opening set is fixed in advance.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Joint

open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.Qrom Observer Merkle

abbrev Index := Fin (2^24)
abbrev Row := Leaf.Row 0

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {A B W : Type} [Fintype W]
  (opened : Finset Index) (known : A → Shown opened → Row)
  (finish : A → Leaf.Exposure opened → B)
  (obs : B → Strategy WhirQromX W WhirQromY) (aux : B → Aux WhirQromX W) (q : B → ℕ)
  (f : Ω → A) (rows : Ω → Index → Row)

def treeTest (σ : Keyed.Salts) :=
  avg fun r => avg fun H : Leaf.Oracle =>
    let salts := fun j => σ ((openedEquiv opened j).val)
    let d := fun i : Hidden opened =>
      let pos := (unopenedEquiv opened i).val
      H (Leaf.key (Leaf.payload (rows r pos)) (σ pos)) 0
    let tree := Leaf.tree 24 opened (fun i => Leaf.payload (rows r i.val)) salts H d
    let b := finish (f r) tree
    accept (obs b) (aux b) (q b) H

def treeSim (g : Ω' → A) :=
  unifExpect g fun a =>
    Leaf.ideal 24 opened (fun i => Leaf.payload (known a i))
      (fun t => obs (finish a t)) (fun t => aux (finish a t)) (fun t => q (finish a t))

def output := Leaf.output 24 opened (fun a i => Leaf.payload (known a i)) finish

def unopened (r : Ω) := Leaf.hidden opened (fun i => Leaf.payload (rows r i))

theorem tree_eq (reveal : ∀ r i, known (f r) i = rows r i.val) :
    treeTest opened finish obs aux q f rows =
      tableTest (Leaf.partition opened) (output opened known finish) obs aux q f
        (unopened opened rows) := by
  funext σ
  refine congrArg avg (funext fun r => ?_)
  have same : (fun i => Leaf.payload (known (f r) i)) =
      (fun i : Shown opened => Leaf.payload (rows r i.val)) := by
    funext i; rw [reveal]
  unfold Salt.run output Leaf.output
  dsimp only
  rw [same]
  rfl

theorem sim_eq (g : Ω' → A) :
    treeSim opened known finish obs aux q g =
      simulated (output opened known finish) obs aux q g := by
  unfold treeSim simulated
  refine congrArg (unifExpect g) (funext fun a => ?_)
  rw [Leaf.ideal_eq]
  rfl

variable {k : ℕ} {R U : Type} [Fintype R] [Fintype U] [Nonempty U] [Fintype A]
  {point targets : Array GoldilocksExt5} {polys : Columns} {xs : Fin k → GoldilocksField}
  (h : honest point targets polys) (hk : k ≤ sampleCap) (inj : Function.Injective xs)
  (nz : ∀ i, xs i ≠ 0) (rest : Downstream R) (wrap : Public k R → U → A)

set_option exponentiation.threshold 512 in
/-- Only the three statistical terms. The computational cost of using
the keyed salt derivation is separate. -/
theorem statistical : Leaf.rate + (1:ℝ)/2^319 ≤ 1/2^178 := by
  norm_num [Leaf.rate]

include h hk inj nz in
theorem first_tree (table : Coins U → Index → Row) (queries : ∀ b, q b ≤ 2^64)
    (reveal : ∀ r i, known (actual point polys xs rest wrap r) i = table r i.val) :
    let t := treeTest opened finish obs aux q (actual point polys xs rest wrap) table
    let sim := treeSim opened known finish obs aux q (ideal point targets xs rest wrap)
    Keyed.Bounded t ∧
    |(avg fun key => t (Keyed.derive key)) - sim| ≤
      Keyed.byteGap (Keyed.byteTest t) + (Leaf.rate + 1/(2:ℝ)^319) := by
  dsimp only
  rw [tree_eq opened known finish obs aux q _ _ reveal,sim_eq,←Keyed.operational]
  exact m22 (Leaf.partition opened) (output opened known finish) obs aux q h hk inj nz rest wrap
    (unopened opened table) queries (fun r shown =>
      Leaf.output_off 24 opened _ finish (fun i => Leaf.payload (table r i)) _ shown)

end Cryptix.CertiAkita.BlindedHop.Joint
