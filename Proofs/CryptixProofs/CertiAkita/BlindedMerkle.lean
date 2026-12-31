import CryptixProofs.CertiWHIR.Theory.WhirZk

/-!
# Indexed salted Merkle addresses

The classical Merkle game distinguishes leaf positions by an explicit
index in the oracle address. This is a hypothesis of the indexed game.
No property of the concrete serialized WHIR leaf hash is used here.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Merkle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.WhirZk
open scoped Classical

abbrev Address (L : ℕ) (Row Digest : Type) := SaltedMerkleQuery L Row Salt64 Digest

def addressEquiv (L : ℕ) (Row Digest : Type) :
    Address L Row Digest ≃ ((Fin L × Row × Salt64) ⊕ (Digest × Digest)) where
  toFun
    | .leaf i r σ => .inl (i,r,σ)
    | .compress a b => .inr (a,b)
  invFun
    | .inl (i,r,σ) => .leaf i r σ
    | .inr (a,b) => .compress a b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

scoped instance addressFintype (L : ℕ) (Row Digest : Type) [Fintype Row] [Fintype Digest] :
    Fintype (Address L Row Digest) :=
  Fintype.ofEquiv _ (addressEquiv L Row Digest).symm

variable {L : ℕ} {Row Digest : Type} (opened : Finset (Fin L))

abbrev Hidden := Fin (Finset.univ \ opened).card
abbrev Shown := {i : Fin L // i ∈ opened}
abbrev Salts := Fin opened.card → Salt64

def location (rows : Fin L → Row) (i : Hidden opened) (σ : Salt64) : Address L Row Digest :=
  let j := (unopenedEquiv opened i).val
  .leaf j (rows j) σ

def visible (known : Shown opened → Row) (salts : Salts opened) (j : Fin opened.card) :
    Address L Row Digest :=
  let i := openedEquiv opened j
  .leaf i.val (known i) (salts j)

/-- An index distinguishes even identical payloads with identical salts. -/
theorem index_injective (rows : Fin L → Row) (σ : Hidden opened → Salt64) :
    Function.Injective (fun i => location (Digest := Digest) opened rows i (σ i)) := by
  intro i j eq
  apply (unopenedEquiv opened).injective
  exact Subtype.ext (SaltedMerkleQuery.leaf.inj eq).1

theorem salt_injective (rows : Fin L → Row) (i : Hidden opened) :
    Function.Injective (location (Digest := Digest) opened rows i) :=
  fun _ _ eq => (SaltedMerkleQuery.leaf.inj eq).2.2

theorem separate (rows : Fin L → Row) (known : Shown opened → Row) (salts : Salts opened)
    (i : Hidden opened) (σ : Salt64) (j : Fin opened.card) :
    visible (Digest := Digest) opened known salts j ≠ location opened rows i σ := by
  intro eq
  have he := (SaltedMerkleQuery.leaf.inj eq).1
  exact (Finset.mem_sdiff.mp (unopenedEquiv opened i).property).2
    (he ▸ (openedEquiv opened j).property)

theorem queryFin_run {X : Type} (H : X → Digest) {n : ℕ} (queries : Fin n → X) :
    (queryFin queries).run H = fun i => H (queries i) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [queryFin,run_queryBind,run_bind,run_pure,ih]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem no_query_run {X A : Type} {S : Finset X}
    {c : OracleComp (fun _ : X => Digest) A} (avoids : NoQueryIn S c)
    {G H : X → Digest} (same : ∀ x, x ∉ S → G x = H x) :
    c.run G = c.run H := by
  induction c with
  | pure a => rfl
  | queryBind x next ih =>
    rw [run_queryBind,run_queryBind,same x avoids.1]
    exact ih _ (avoids.2 _)

/-- Every compression address lies outside the hidden leaf addresses,
including repeated child-digest pairs. -/
theorem layers_same (rows : Fin L → Row) (σ : Hidden opened → Salt64)
    (G H : Address L Row Digest → Digest)
    (same : ∀ x, (∀ i, x ≠ location opened rows i (σ i)) → G x = H x)
    (depth : ℕ) (leaves : List Digest) :
    (buildMerkleLayers (L := L) (Row := Row) (Salt := Salt64) depth leaves).run G =
      (buildMerkleLayers depth leaves).run H := by
  let S := Finset.univ.image (fun i => location (Digest := Digest) opened rows i (σ i))
  have skip (a b : Digest) : SaltedMerkleQuery.compress a b ∉ S := by
    simp [S,location]
  apply no_query_run (noQueryIn_buildMerkleLayers S skip depth leaves)
  intro x hx
  exact same x (fun i eq => hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩))

end Cryptix.CertiAkita.BlindedHop.Merkle
