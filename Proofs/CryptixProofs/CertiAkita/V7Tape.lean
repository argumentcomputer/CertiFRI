import CryptixProofs.CertiAkita.V7Fair
import CryptixProofs.CertiAkita.V7SampleWords
import CryptixProofs.CertiAkita.V7Charge

/-!
# Padded v7 challenge vectors built out of 512-bit blocks

A virtual answer has a disjoint word budget for every Fp5 slot
and a separate sequence of 32-bit query slots. The physical sampler
can stop before this budget. We prove the exact layout, recovery of
the returned values and subuniformity under independent blocks.
An embedding of the live, buffered transcript in this oracle still
requires a simulation argument.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tape

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle
open V7Sample (Blocks)
open scoped Classical

def groups (p : FriParams) := (p.numQueries + 8) / 8

def lanes (g : ℕ) := 32*40 + g

abbrev Pool (g : ℕ) := Blocks (lanes g)

def split (g : ℕ) : Pool g ≃ (Fin 32 → Blocks 40) × (Fin (g*8) → UInt64) :=
  (Equiv.arrowCongr (finSumFinEquiv (m := 32*40) (n := g)).symm
    (Equiv.refl Digest64)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr ((Equiv.arrowCongr finProdFinEquiv.symm
        (Equiv.refl Digest64)).trans (Equiv.curry _ _ _)) (V7Sample.unpack g)))

def bits (w : UInt64) : Option (Fin (2^32)) := some (Fin.ofNat _ w.toNat)

theorem bits_balanced : Fair.Subuniform bits := by
  refine Fair.of_balanced ((Balanced.finMod (w := 64) (b := 32) (by decide)).comp
    (Balanced.of_equiv uint64EquivFin))

def answer (g : ℕ) (pool : Pool g) : Option (Coins 32 (g*8) 32) :=
  Fair.prod (Fair.collect 32 V7Sample.extModel) (Fair.collect (g*8) bits) (split g pool)

theorem points (g : ℕ) : Fair.Subuniform (answer g) := by
  have field := Fair.of_avg (f := V7Sample.extModel) V7Sample.extModel_le
  exact ((field.collect 32).prod (bits_balanced.collect (g*8))).precomp
    (Balanced.of_equiv (split g))

theorem answer_iff (g : ℕ) (pool : Pool g) (coin : Coins 32 (g*8) 32) :
    answer g pool = some coin ↔
      (∀ j, V7Sample.extModel ((split g pool).1 j) = some (coin.1 j)) ∧
      (∀ i, Fin.ofNat (2^32) ((split g pool).2 i).toNat = coin.2 i) := by
  simp only [answer,Fair.prod_iff,Fair.collect_iff,bits,Option.some.injEq]

theorem size (g : ℕ) : 2^512 ≤ Fintype.card (Pool g) := by
  let i : Fin (lanes g) := ⟨0,by unfold lanes;omega⟩
  have inj : Function.Injective (fun d : Digest64 => fun _ : Fin (lanes g) => d) :=
    fun _ _ eq => congrFun eq i
  have h := Fintype.card_le_of_injective _ inj
  rw [card_digest64] at h
  exact h

theorem padded (p : FriParams) :
    p.numQueries + 1 ≤ groups p * 8 ∧ groups p * 8 ≤ p.numQueries + 8 := by
  unfold groups
  omega

variable {X : Type} (g : ℕ)
  (key : X → Option (Σ i, Recording.T 32 (g*8) 32 i × Msg))

def reader : Recording.Reader X (Pool g) 32 (g*8) 32 :=
  ⟨key,fun _ => answer g⟩

theorem fair : Recording.Fair (reader g key) :=
  Fair.reader _ fun _ => points g

end Cryptix.CertiAkita.V7.Tape
