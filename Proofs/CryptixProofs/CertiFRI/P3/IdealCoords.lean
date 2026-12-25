import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Model
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.Theory.Oracle.Split

/-!
# The coordinates of an answer of the field-level oracle

The field-level oracle `IdealAns fslots slots width` answers a sponge query with the next sponge
state (a digest) and a challenge (`fslots` elements of `Fp3Model` and `slots` numbers below
`2 ^ width`), and a Merkle query with a digest. This file writes every answer as a family of
independent coordinates (`idealCoords`): the state, each base coordinate of each field
challenge, and each number; a Merkle answer has the one coordinate of its digest. The
coordinate oracle `SplitAns (IdealB fslots slots width)` answers each coordinate as its own
query (`Theory/Oracle/Split.lean`).

* `ChalIdx fslots slots`: the coordinates of a sponge answer, `state`, `field k c`, `bits t`.
* `idealCoords`: the equivalence of an answer with the family of its coordinates.
* `readCoord`, `readCoord_idealCoords`: reading a named coordinate of a sponge answer.
-/

namespace Cryptix.CertiFRI.P3.IdealCoords

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open GoldilocksExt3

/-- The field-level oracle over `GoldilocksExt3` with 32-byte digests. -/
abbrev IdealAns (fslots slots width : ℕ) :=
  STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width

/-- The queries of the field-level oracle. -/
abbrev IdealQ :=
  SpongeQuery (SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) Digest
    (HashQuery Fp3Model Digest)

/-- The coordinates of a sponge answer: the next state, the base coordinate `c` of the field
challenge `k`, the number `t`. -/
abbrev ChalIdx (fslots slots : ℕ) : Type := Unit ⊕ ((Fin fslots × Fin 3) ⊕ Fin slots)

variable {fslots slots : ℕ}

/-- The type of a coordinate of a sponge answer. -/
abbrev ChalB (width : ℕ) : ChalIdx fslots slots → Type :=
  Sum.elim (fun _ => Digest) (Sum.elim (fun _ => GoldilocksField) fun _ => Fin (2 ^ width))

noncomputable instance (width : ℕ) : ∀ j : ChalIdx fslots slots, Fintype (ChalB width j)
  | .inl _ => inferInstanceAs (Fintype Digest)
  | .inr (.inl _) => inferInstanceAs (Fintype GoldilocksField)
  | .inr (.inr _) => inferInstanceAs (Fintype (Fin (2 ^ width)))

instance (width : ℕ) : ∀ j : ChalIdx fslots slots, Nonempty (ChalB width j)
  | .inl _ => inferInstanceAs (Nonempty Digest)
  | .inr (.inl _) => ⟨(0 : GoldilocksField)⟩
  | .inr (.inr _) => ⟨⟨0, Nat.two_pow_pos _⟩⟩

/-- An element of `Fp3Model` as its three coordinates. -/
def fp3Equiv : Fp3Model ≃ (Fin 3 → GoldilocksField) where
  toFun y := ![y.c0, y.c1, y.c2]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

/-- A sponge answer as the family of its coordinates. -/
def chalEquiv (fslots slots width : ℕ) :
    Digest × UTensorAns Fp3Model fslots slots width ≃
      ∀ j : ChalIdx fslots slots, ChalB width j where
  toFun y j := match j with
    | .inl _ => y.1
    | .inr (.inl (k, c)) => fp3Equiv (y.2.1 k) c
    | .inr (.inr t) => y.2.2 t
  invFun w := (w (.inl ()), (fun k => fp3Equiv.symm fun c => w (.inr (.inl (k, c))),
    fun t => w (.inr (.inr t))))
  left_inv y := by
    obtain ⟨d, f, b⟩ := y
    simp
  right_inv w := by
    funext j
    rcases j with _ | (⟨k, c⟩ | t)
    · rfl
    · exact congrFun (fp3Equiv.apply_symm_apply fun c => w (.inr (.inl (k, c)))) c
    · rfl

/-- The number of coordinates of an answer. -/
def idealN (fslots slots : ℕ) : IdealQ → ℕ
  | .chal _ _ _ => Fintype.card (ChalIdx fslots slots)
  | .other _ => 1

/-- The position of a named coordinate of a sponge answer. -/
noncomputable def chalPos (fslots slots : ℕ) : ChalIdx fslots slots ≃ Fin (Fintype.card (ChalIdx fslots slots)) :=
  Fintype.equivFin _

/-- The type of a coordinate of an answer. -/
noncomputable def IdealB (fslots slots width : ℕ) : (x : IdealQ) → Fin (idealN fslots slots x) → Type
  | .chal _ _ _, i => ChalB width ((chalPos fslots slots).symm i)
  | .other _, _ => Digest

noncomputable instance (fslots slots width : ℕ) :
    ∀ (x : IdealQ) (i : Fin (idealN fslots slots x)), Fintype (IdealB fslots slots width x i)
  | .chal _ _ _, i => inferInstanceAs (Fintype (ChalB width ((chalPos fslots slots).symm i)))
  | .other _, _ => inferInstanceAs (Fintype Digest)

instance (fslots slots width : ℕ) :
    ∀ (x : IdealQ) (i : Fin (idealN fslots slots x)), Nonempty (IdealB fslots slots width x i)
  | .chal _ _ _, i => inferInstanceAs (Nonempty (ChalB width ((chalPos fslots slots).symm i)))
  | .other _, _ => inferInstanceAs (Nonempty Digest)

/-- **An answer of the field-level oracle as the family of its coordinates.** -/
noncomputable def idealCoords (fslots slots width : ℕ) :
    ∀ x : IdealQ, IdealAns fslots slots width x ≃ ∀ i, IdealB fslots slots width x i
  | .chal _ _ _ => (chalEquiv fslots slots width).trans
      (Equiv.piCongrLeft' (ChalB width) (chalPos fslots slots))
  | .other _ => (Equiv.funUnique (Fin 1) Digest).symm

/-- The coordinate oracle of the field-level oracle. -/
abbrev CoordAns (fslots slots width : ℕ) := SplitAns (IdealB fslots slots width)

/-- The coordinate query of the named coordinate `j` of the sponge query `x`. -/
noncomputable def chalCoord (fslots slots : ℕ) (i : ℕ) (prev : Digest)
    (m : SpongeStarkMsg Goldilocks GoldilocksExt3 Digest) (j : ChalIdx fslots slots) :
    Σ x : IdealQ, Fin (idealN fslots slots x) :=
  ⟨.chal i prev m, chalPos fslots slots j⟩

theorem cast_pi_apply {ι : Type} {P : ι → Type} (f : ∀ a, P a) {a b : ι} (h : a = b) :
    cast (congrArg P h) (f a) = f b := by
  subst h
  rfl

/-- Read the answer to the coordinate query of the named coordinate `j` as a value of its type. -/
noncomputable def readCoord {fslots slots width : ℕ} {i : ℕ} {prev : Digest}
    {m : SpongeStarkMsg Goldilocks GoldilocksExt3 Digest} (j : ChalIdx fslots slots)
    (v : CoordAns fslots slots width (chalCoord fslots slots i prev m j)) : ChalB width j :=
  cast (congrArg (ChalB width) ((chalPos fslots slots).symm_apply_apply j)) v

theorem readCoord_idealCoords {fslots slots width : ℕ} {i : ℕ} {prev : Digest}
    {m : SpongeStarkMsg Goldilocks GoldilocksExt3 Digest} (j : ChalIdx fslots slots)
    (y : IdealAns fslots slots width (.chal i prev m)) :
    readCoord (i := i) (prev := prev) (m := m) j
      (idealCoords fslots slots width (.chal i prev m) y (chalPos fslots slots j)) =
        chalEquiv fslots slots width y j := by
  unfold readCoord idealCoords
  exact cast_pi_apply (P := ChalB width) (chalEquiv fslots slots width y)
    ((chalPos fslots slots).symm_apply_apply j)

/-- The coordinate query of a Merkle query. -/
def otherCoord (fslots slots : ℕ) (q : HashQuery Fp3Model Digest) :
    Σ x : IdealQ, Fin (idealN fslots slots x) :=
  ⟨.other q, ⟨0, Nat.one_pos⟩⟩

theorem idealCoords_other (fslots slots width : ℕ) (q : HashQuery Fp3Model Digest)
    (y : IdealAns fslots slots width (.other q)) :
    idealCoords fslots slots width (.other q) y ⟨0, Nat.one_pos⟩ = y := rfl

@[simp] theorem chalEquiv_state (fslots slots width : ℕ)
    (y : Digest × UTensorAns Fp3Model fslots slots width) :
    chalEquiv fslots slots width y (.inl ()) = y.1 := rfl

@[simp] theorem chalEquiv_field (fslots slots width : ℕ)
    (y : Digest × UTensorAns Fp3Model fslots slots width) (k : Fin fslots) (c : Fin 3) :
    chalEquiv fslots slots width y (.inr (.inl (k, c))) = fp3Equiv (y.2.1 k) c := rfl

@[simp] theorem chalEquiv_bits (fslots slots width : ℕ)
    (y : Digest × UTensorAns Fp3Model fslots slots width) (t : Fin slots) :
    chalEquiv fslots slots width y (.inr (.inr t)) = y.2.2 t := rfl

end Cryptix.CertiFRI.P3.IdealCoords
