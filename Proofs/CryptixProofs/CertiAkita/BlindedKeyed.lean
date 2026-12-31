import CryptixProofs.CertiAkita.BlindedLeaf
import CryptixProofs.CertiAkita.BlindedHopHvzk
import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamirZk

/-!
# One keyed salt vector for the M22 first tree

A single uniform 32-byte key drives the prover's salt derivation at
every leaf. The comparison experiment samples a uniform function on
the same indices. Its restriction to any fixed partition has the law
of independent shown and hidden vectors.

The distinguisher receives the complete salt vector. Its value can be
the acceptance probability of an observer after further randomness.
The keyed distinguishing gap remains an explicit term for that test.
No efficiency claim or numerical PRF assumption is made here.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Keyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
  Cryptix.CertiWHIR Cryptix.CertiWHIR.WhirZk

abbrev Key := Fin 32 → Fin 256
abbrev Bytes := {bs : ByteArray // bs.size = 32}
abbrev Salts := Fin (2^24) → Salt64

/-- Each of the 32 bytes occupies its original position in the seed. -/
def codec : Key ≃ Bytes where
  toFun k := ⟨⟨Array.ofFn (fun i => UInt8.ofFin (k i))⟩,by simp [ByteArray.size]⟩
  invFun b i := (b.val.data[i.val]'(i.isLt.trans_eq b.property.symm)).toFin
  left_inv k := by
    funext i
    simp only [Array.getElem_ofFn,UInt8.toFin_ofFin]
  right_inv b := by
    apply Subtype.ext
    apply ByteArray.ext
    apply Array.ext
    · exact (Array.size_ofFn ..).trans b.property.symm
    · intro i h h'
      simp only [Array.getElem_ofFn,UInt8.ofFin_toFin]

theorem codec_size (k : Key) : (codec k).val.size = 32 := (codec k).property

theorem card_key : Fintype.card Key = 2^256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide +kernel

def derive (k : Key) : Salts := fun i =>
  Leaf.saltDigest.symm ((Prover.SaltDeriver.init (codec k).val).deriveDigest (2^24) i.val)

theorem derive_bytes (k : Key) (i : Fin (2^24)) :
    Leaf.encode (derive k i) = Prover.deriveZkLeafSalt (codec k).val (2^24) i.val :=
  Leaf.prover_bytes _ _ _

theorem derive_m22 (k : Key) (i : Fin (2^24)) :
    (Leaf.codec (derive k i)).val = Prover.deriveZkLeafSalt (codec k).val leaves i.val := by
  rw [Leaf.codec_encode,leaf_shape.1,derive_bytes]

def Bounded (test : Salts → ℝ) : Prop := ∀ σ, 0 ≤ test σ ∧ test σ ≤ 1

/-- One fixed set of queries, returning the entire function table.
The distinguisher uses the same test in both experiments. -/
def prfGap (test : Salts → ℝ) : ℝ :=
  |(avg fun k => test (derive k)) - avg test|

variable {I J : Type} (packing : I ⊕ J ≃ Fin (2^24))
  (f : (J → Salt64) → (I → Salt64) → ℝ)

def split : Salts ≃ (J → Salt64) × (I → Salt64) :=
  (Equiv.arrowCongr packing.symm (Equiv.refl Salt64)).trans
    ((Equiv.sumArrowEquivProdArrow I J Salt64).trans (Equiv.prodComm _ _))

def observe (σ : Salts) : ℝ :=
  f (fun j => σ (packing (.inr j))) (fun i => σ (packing (.inl i)))

theorem bounded (h : ∀ shown hidden, 0 ≤ f shown hidden ∧ f shown hidden ≤ 1) :
    Bounded (observe packing f) := fun _ => h _ _

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem uniform_eq :
    avg (observe packing f) = avg fun shown => avg fun hidden => f shown hidden := by
  let g := fun p : (J → Salt64) × (I → Salt64) => f p.1 p.2
  exact (avg_equiv (split packing) g).trans (avg_prod g)

theorem transfer :
    |(avg fun k => observe packing f (derive k)) -
      (avg fun shown => avg fun hidden => f shown hidden)| = prfGap (observe packing f) := by
  rw [prfGap,uniform_eq]

theorem reduce {z ε : ℝ} (h : |(avg fun shown => avg fun hidden => f shown hidden) - z| ≤ ε) :
    |(avg fun k => observe packing f (derive k)) - z| ≤ prfGap (observe packing f) + ε :=
  (abs_sub_le _ _ _).trans (add_le_add (transfer packing f).le h)

end Cryptix.CertiAkita.BlindedHop.Keyed
