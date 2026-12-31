import CryptixProofs.CertiAkita.BlindedLeafGame
import CryptixProofs.CertiAkita.BlindedHopHvzk

/-!
# Complete unindexed WHIR trees at M22

A tree is sampled at a fixed round and fixed set of openings. The
auxiliary register can depend on the entire tree and any common
public output. The salt indices in the two groups form a bijection
with the original leaf indices.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Leaf

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirZk
open scoped Classical

open Cryptix.CertiFRI.Zk Cryptix.CertiWHIR.Exec.Refines Merkle Observer

variable {L : ℕ} (depth : ℕ) (opened : Finset (Fin L))

def partition : Hidden opened ⊕ Fin opened.card ≃ Fin L :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (openedEquiv opened) ((unopenedEquiv opened).trans
      (Equiv.subtypeEquivRight (fun i => by simp)))).trans
        (Equiv.sumCompl (fun i : Fin L => i ∈ opened)))

theorem partition_hidden (i : Hidden opened) :
    partition opened (.inl i) = (unopenedEquiv opened i).val := rfl

theorem partition_open (i : Fin opened.card) :
    partition opened (.inr i) = (openedEquiv opened i).val := rfl

variable {A B : Type*} (known : A → Shown opened → Payload)
  (finish : A → Exposure opened → B)

def output (a : A) (salts : Salts opened) (H : Oracle) (d : Hidden opened → WhirQromY) :=
  finish a (record depth opened (known a) salts H d)

theorem output_off (rows : Fin L → Payload) (a : A) (salts : Salts opened) :
    Off (hidden opened rows) salts (output depth opened known finish a salts) :=
  fun σ fresh G H d same =>
    congrArg (finish a) (invariant depth opened rows (known a) salts σ fresh G H d same)

def height (k : Fin 5) := cert.params.activeParams.roundLeaves k.val

def width (k : Fin 5) :=
  let p := cert.params.activeParams
  if k.val == 0 then whirRound0Cols p.numCols (some GoldilocksExt5.zero) *
    (2 ^ p.foldingFactor) * 8 else (2 ^ p.foldingFactor) * 40

theorem profile (k : Fin 5) :
    height k = 24 - k.val ∧ width k = (if k.val == 0 then 1600 else 320) ∧
    width k + 64 ≤ whirMaxHashBytes ∧ cert.params.activeParams.mode.leafDomain = .whirZkLeaf := by
  fin_cases k <;> decide +kernel

abbrev Row (k : Fin 5) := {bs : ByteArray // bs.size = width k}

def payload {k : Fin 5} (r : Row k) : Payload :=
  ⟨r.val,by rw [r.property]; exact (profile k).2.2.1⟩

theorem leaf_bytes {k : Fin 5} (r : Row k) (σ : Salt64) :
    ((payload r).val ++ encode σ).size = (if k.val == 0 then 1664 else 384) := by
  change (r.val ++ encode σ).size = _
  rw [ByteArray.size_append,encode_size,r.property,(profile k).2.1]
  split <;> rfl

/-- Each fixed round separately, with the verifier's actual width
and height. The theorem makes no independence assertion across rounds. -/
theorem m22 {W : Type*} [Fintype W] (k : Fin 5)
    (opened : Finset (Fin (2 ^ height k))) (rows : Fin (2 ^ height k) → Row k)
    (obs : Exposure opened → Strategy WhirQromX W WhirQromY)
    (aux : Exposure opened → Aux WhirQromX W) (q : Exposure opened → ℕ)
    (queries : ∀ b, q b ≤ 2^64) :
    |real (height k) opened (fun i => payload (rows i)) obs aux q -
      ideal (height k) opened (fun i => payload (rows i.val)) obs aux q| ≤ rate := by
  have cap : 2 ^ height k ≤ (2 : ℕ)^24 := by
    rw [(profile k).1]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact bound _ _ _ _ _ _ cap queries

end Cryptix.CertiAkita.BlindedHop.Leaf
