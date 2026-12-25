import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.P3.GoldilocksExt3
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Model

/-!
# Concrete Finite Ideal-Sponge `SpongeDbBridge` & `CompInDomain` Discharge

Concretely instantiates the abstract `SpongeDbBridge` interface from `StarkPinnedQrom.lean`
and eliminates the abstract `(X, Y, bridge, encQuery, opY, y0, CompInDomain)` parameters
completely for CertiFRI's pinned STARK verifiers:

1. **Explicit finite query domain `X := BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax`**:
   the subtype `{ q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) //
   InSpongeQueryBound stepMax chunkMax rowMax q }` bounding sponge step index `< stepMax`,
   sponge chunk length `≤ chunkMax`, and Merkle leaf row length `≤ rowMax` (binary compressions
   `.node a b` are unrestricted since `D_dig × D_dig` is already finite), with explicit `Fintype`
   and `DecidableEq` instances.
2. **Explicit finite answer space `Y := ConcreteSpongeAns D_dig K fslots slots width`**
   (`D_dig × UTensorAns K fslots slots width`):
   - `concreteSpongeBridge` with proved `decQuery_inj`, `concreteSpongeBridge_hEnc`,
     `concreteSpongeBridge_hObs`, `concreteSpongeBridge_hObsSome`, and
     `concreteSpongeBridge_hExtract`.
   - `concreteOpY`, `concreteY0`, `concreteOpY_y0` for `D_dig = Cryptix.CertiFRI.P3.Digest` and any
     `[AddGroup K]` (specifically `Fp3Model`): word-wise XOR on 32-byte `Digest`, additive
     group translation on `Fin fslots → K`, and bitwise XOR on `Fin slots → Fin (2 ^ width)`.
3. **Concrete `CompInDomain` discharge (`compInDomain_batchComp_of_accepts`)**:
   proves that for explicit computable bounds `(pinnedSpongeMaxSteps, pinnedSpongeChunkMax,
   pinnedSpongeRowMax)` depending ONLY on `(sys, B, M)`, every covered attempt `a` accepted
   by `batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true` automatically satisfies
   `CompInDomain (concreteEncQuery ...) (batchComp s₀ M sys B multiArity a) f` — removing
   `CompInDomain` from the adversary forgery event entirely.
-/

namespace Cryptix.CertiFRI.Qrom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr

/-! ## 1. Finite Bounded Query Domain & Answer Space -/

section ConcreteTypes

variable {F EF D_dig K : Type}

/-- Equivalence between `Observation F EF D_dig` and `F ⊕ EF ⊕ D_dig`. -/
def observationEquiv (F EF D_dig : Type) : Observation F EF D_dig ≃ F ⊕ EF ⊕ D_dig where
  toFun
    | .base a => .inl a
    | .ext e => .inr (.inl e)
    | .digest d => .inr (.inr d)
  invFun
    | .inl a => .base a
    | .inr (.inl e) => .ext e
    | .inr (.inr d) => .digest d
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

noncomputable instance instFintypeObservation [Fintype F] [Fintype EF] [Fintype D_dig] :
    Fintype (Observation F EF D_dig) :=
  Fintype.ofEquiv _ (observationEquiv F EF D_dig).symm

/-- Bound predicate carving out the finite subset of `SpongeQuery` exercised by a pinned batch
verifier: sponge step `< stepMax`, sponge chunk length `≤ chunkMax`, and Merkle leaf row
array length `≤ rowMax` (compression queries `.node a b` are already finite). -/
def InSpongeQueryBound (stepMax chunkMax rowMax : ℕ) :
    SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) → Prop
  | .chal i _ m => i < stepMax ∧ m.chunk.length ≤ chunkMax
  | .other (.rows xs) => xs.size ≤ rowMax
  | .other (.node _ _) => True

instance instDecidablePredInSpongeQueryBound (stepMax chunkMax rowMax : ℕ) :
    DecidablePred
      (InSpongeQueryBound (F := F) (EF := EF) (D_dig := D_dig) (K := K) stepMax chunkMax rowMax) :=
  fun q => by
    cases q with
    | chal i prev m =>
      unfold InSpongeQueryBound
      infer_instance
    | other hq =>
      cases hq with
      | rows xs =>
        unfold InSpongeQueryBound
        infer_instance
      | node a b =>
        unfold InSpongeQueryBound
        infer_instance

/-- Concrete finite query domain `X` for the ideal sponge + Merkle random oracle. -/
abbrev BoundedSpongeQuery (F EF D_dig K : Type) (stepMax chunkMax rowMax : ℕ) : Type :=
  { q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig) //
      InSpongeQueryBound stepMax chunkMax rowMax q }

/-- Concrete finite answer space `Y := D_dig × UTensorAns K fslots slots width`. -/
abbrev ConcreteSpongeAns (D_dig K : Type) (fslots slots width : ℕ) : Type :=
  D_dig × UTensorAns K fslots slots width

private abbrev BoundedListCode (α : Type) (m : ℕ) : Type :=
  Σ n : Fin (m + 1), Fin n.val → α

private def encodeBoundedList {α : Type} {m : ℕ} (l : List α) (hl : l.length ≤ m) :
    BoundedListCode α m :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l[i.val]'i.isLt⟩

private def decodeBoundedList {α : Type} {m : ℕ} (c : BoundedListCode α m) : List α :=
  List.ofFn c.2

private theorem decode_encodeBoundedList {α : Type} {m : ℕ} (l : List α) (hl : l.length ≤ m) :
    decodeBoundedList (encodeBoundedList l hl) = l := by
  simp [decodeBoundedList, encodeBoundedList]

private abbrev BoundedQueryCode (F EF D_dig K : Type) (stepMax chunkMax rowMax : ℕ) : Type :=
  (Fin stepMax × D_dig × Bool × BoundedListCode (Observation F EF D_dig) chunkMax) ⊕
    (BoundedListCode K rowMax ⊕ (D_dig × D_dig))

private def encodeBoundedQuery {stepMax chunkMax rowMax : ℕ} :
    BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax →
      BoundedQueryCode F EF D_dig K stepMax chunkMax rowMax
  | ⟨.chal i prev (.absorb c), h⟩ => .inl (⟨i, h.1⟩, prev, false, encodeBoundedList c h.2)
  | ⟨.chal i prev (.squeeze c), h⟩ => .inl (⟨i, h.1⟩, prev, true, encodeBoundedList c h.2)
  | ⟨.other (.rows xs), h⟩ =>
      .inr (.inl (encodeBoundedList xs.toList (by rw [Array.length_toList]; exact h)))
  | ⟨.other (.node a b), _⟩ => .inr (.inr (a, b))

private def decodeBoundedQueryRaw {stepMax chunkMax rowMax : ℕ} :
    BoundedQueryCode F EF D_dig K stepMax chunkMax rowMax →
      SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig)
  | .inl (i, prev, false, c) => .chal i.val prev (.absorb (decodeBoundedList c))
  | .inl (i, prev, true, c) => .chal i.val prev (.squeeze (decodeBoundedList c))
  | .inr (.inl c) => .other (.rows (decodeBoundedList c).toArray)
  | .inr (.inr (a, b)) => .other (.node a b)

private theorem decode_encodeBoundedQuery {stepMax chunkMax rowMax : ℕ}
    (x : BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax) :
    decodeBoundedQueryRaw (encodeBoundedQuery x) = x.1 := by
  rcases x with ⟨q, hq⟩
  cases q with
  | chal i prev m =>
    cases m with
    | absorb c => simp [encodeBoundedQuery, decodeBoundedQueryRaw, decodeBoundedList, encodeBoundedList]
    | squeeze c => simp [encodeBoundedQuery, decodeBoundedQueryRaw, decodeBoundedList, encodeBoundedList]
  | other h =>
    cases h with
    | rows xs =>
      simp only [encodeBoundedQuery, decodeBoundedQueryRaw, decode_encodeBoundedList,
        Array.toArray_toList]
    | node a b => rfl

private theorem encodeBoundedQuery_inj {stepMax chunkMax rowMax : ℕ} :
    Function.Injective
      (encodeBoundedQuery (F := F) (EF := EF) (D_dig := D_dig) (K := K)
        (stepMax := stepMax) (chunkMax := chunkMax) (rowMax := rowMax)) := by
  intro x₁ x₂ h
  apply Subtype.ext
  have := congrArg decodeBoundedQueryRaw h
  simpa [decode_encodeBoundedQuery] using this

noncomputable instance instFintypeBoundedSpongeQuery
    [Fintype F] [Fintype EF] [Fintype D_dig] [Fintype K]
    (stepMax chunkMax rowMax : ℕ) :
    Fintype (BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax) :=
  Fintype.ofInjective _ encodeBoundedQuery_inj

end ConcreteTypes

/-! ## 2. Concrete `SpongeDbBridge` & `encQuery` Instantiation -/

section ConcreteBridgeDef

variable (F EF D_dig K : Type) (fslots slots width stepMax chunkMax rowMax : ℕ)

/-- Concrete syntactic bridge for the finite bounded ideal sponge + Merkle oracle
`(X := BoundedSpongeQuery ..., Y := D_dig × UTensorAns K fslots slots width)`. -/
def concreteSpongeBridge :
    SpongeDbBridge F EF D_dig K fslots slots width
      (BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax)
      (ConcreteSpongeAns D_dig K fslots slots width) where
  decQuery x := some x.1
  decQuery_inj h₁ h₂ := Subtype.ext (Option.some.inj (h₁.trans h₂.symm))
  obs _ y := some y.1
  extractChal y := y.2

/-- Partial encoder mapping any `SpongeQuery` within `(stepMax, chunkMax, rowMax)` into
`BoundedSpongeQuery`. -/
def concreteEncQuery
    (q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig)) :
    Option (BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax) :=
  if h : InSpongeQueryBound stepMax chunkMax rowMax q then some ⟨q, h⟩ else none

/-- Concrete `STAnsSponge` oracle induced by a classical random oracle `H : X → Y`. -/
abbrev concreteSpongeOracle [Inhabited D_dig] [Field K]
    (H : BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax →
      ConcreteSpongeAns D_dig K fslots slots width) :
    ∀ q, STAnsSponge F EF D_dig K fslots slots width q :=
  (concreteSpongeBridge F EF D_dig K fslots slots width stepMax chunkMax rowMax).oracleOf
    (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax) H

theorem concreteSpongeBridge_hEnc
    (q : SpongeQuery (SpongeStarkMsg F EF D_dig) D_dig (HashQuery K D_dig))
    (x : BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax)
    (h : concreteEncQuery F EF D_dig K stepMax chunkMax rowMax q = some x) :
    (concreteSpongeBridge F EF D_dig K fslots slots width stepMax chunkMax rowMax).decQuery x =
      some q := by
  unfold concreteEncQuery at h
  split_ifs at h with hq
  simp only [Option.some.injEq] at h
  subst h
  rfl

theorem concreteSpongeBridge_hObsSome
    (x : BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax)
    (y : ConcreteSpongeAns D_dig K fslots slots width)
    (_ : ((concreteSpongeBridge F EF D_dig K fslots slots width stepMax chunkMax rowMax).decQuery x).isSome) :
    ((concreteSpongeBridge F EF D_dig K fslots slots width stepMax chunkMax rowMax).obs x y).isSome :=
  rfl

theorem concreteSpongeBridge_hObs [Fintype D_dig] [Nonempty D_dig] [Fintype K]
    (x : BoundedSpongeQuery F EF D_dig K stepMax chunkMax rowMax) (z : D_dig) :
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun y : ConcreteSpongeAns D_dig K fslots slots width =>
        (concreteSpongeBridge F EF D_dig K fslots slots width stepMax chunkMax rowMax).obs x y =
          some z)
      (1 / (Fintype.card D_dig : ℝ)) := by
  refine ⟨({z} : Finset D_dig) ×ˢ (Finset.univ : Finset (UTensorAns K fslots slots width)), ?_, ?_⟩
  · have hpos : (Fintype.card D_dig : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_prod (α := D_dig) (β := UTensorAns K fslots slots width), Nat.cast_mul]
    field_simp [hpos]
    exact le_rfl
  · intro y hy
    simp only [concreteSpongeBridge, Option.some.injEq] at hy
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hy, Finset.mem_univ _⟩

theorem concreteSpongeBridge_hExtract [Fintype D_dig] [Fintype K]
    (p : UTensorAns K fslots slots width → Prop) (e : ℝ)
    (hp : Cryptix.CertiFRI.Oracle.FractionLE p e) :
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun y : ConcreteSpongeAns D_dig K fslots slots width =>
        p ((concreteSpongeBridge F EF D_dig K fslots slots width stepMax chunkMax rowMax).extractChal y))
      e := by
  obtain ⟨Bp, hBp, hmem⟩ := hp
  refine ⟨(Finset.univ : Finset D_dig) ×ˢ Bp, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Nat.cast_mul,
      Fintype.card_prod (α := D_dig) (β := UTensorAns K fslots slots width), Nat.cast_mul]
    calc (Fintype.card D_dig : ℝ) * (Bp.card : ℝ)
        ≤ (Fintype.card D_dig : ℝ) * (e * (Fintype.card (UTensorAns K fslots slots width) : ℝ)) :=
          mul_le_mul_of_nonneg_left hBp (Nat.cast_nonneg _)
      _ = e * ((Fintype.card D_dig : ℝ) * (Fintype.card (UTensorAns K fslots slots width) : ℝ)) := by
          ring
  · intro y hy
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem y.2 hy⟩

end ConcreteBridgeDef

/-! ## 3. Concrete Reversible XOR / Additive Oracle Permutation (`Digest × UTensorAns`) -/

section ConcretePermOracle

open Cryptix.CertiFRI.P3

/-- Zero 32-byte digest (all zero 32-bit words). -/
def digestZero : Digest := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Word-wise bitwise XOR on 32-byte `Digest`. -/
def digestXor (u y : Digest) : Digest :=
  ⟨u.w0 ^^^ y.w0, u.w1 ^^^ y.w1, u.w2 ^^^ y.w2, u.w3 ^^^ y.w3,
   u.w4 ^^^ y.w4, u.w5 ^^^ y.w5, u.w6 ^^^ y.w6, u.w7 ^^^ y.w7⟩

private theorem uint32_xor_cancel_left (a b : UInt32) : a ^^^ (a ^^^ b) = b := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_xor, ← BitVec.xor_assoc, BitVec.xor_self,
    BitVec.zero_xor]

private theorem uint32_xor_zero (a : UInt32) : a ^^^ (0 : UInt32) = a := by
  apply UInt32.eq_of_toBitVec_eq
  simp

theorem digestXor_involution (u y : Digest) : digestXor u (digestXor u y) = y := by
  cases u; cases y
  simp only [digestXor, uint32_xor_cancel_left]

theorem digestXor_zero (u : Digest) : digestXor u digestZero = u := by
  cases u
  simp only [digestXor, digestZero, uint32_xor_zero]

/-- Bitwise XOR on `Fin (2 ^ width)`. -/
def finXor {width : ℕ} (u y : Fin (2 ^ width)) : Fin (2 ^ width) :=
  ⟨u.val ^^^ y.val, Nat.xor_lt_two_pow u.isLt y.isLt⟩

theorem finXor_involution {width : ℕ} (u y : Fin (2 ^ width)) :
    finXor u (finXor u y) = y := by
  apply Fin.ext
  change u.val ^^^ (u.val ^^^ y.val) = y.val
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem finXor_zero {width : ℕ} (u : Fin (2 ^ width)) :
    finXor u ⟨0, Nat.two_pow_pos width⟩ = u := by
  apply Fin.ext
  exact Nat.xor_zero u.val

/-- Concrete reversible quantum-oracle permutation on `ConcreteSpongeAns Digest K fslots slots width`:
word-wise XOR on the 32-byte digest, additive group shift on field-challenge slots, and bitwise XOR
on bit-challenge slots. -/
def concreteOpY {K : Type} [AddGroup K] {fslots slots width : ℕ}
    (u : ConcreteSpongeAns Digest K fslots slots width) :
    Equiv.Perm (ConcreteSpongeAns Digest K fslots slots width) where
  toFun y := (digestXor u.1 y.1, (fun i => y.2.1 i + u.2.1 i, fun i => finXor (u.2.2 i) (y.2.2 i)))
  invFun y := (digestXor u.1 y.1, (fun i => y.2.1 i - u.2.1 i, fun i => finXor (u.2.2 i) (y.2.2 i)))
  left_inv y := by
    refine Prod.ext (digestXor_involution u.1 y.1) (Prod.ext ?_ ?_)
    · funext i; exact add_sub_cancel_right (y.2.1 i) (u.2.1 i)
    · funext i; exact finXor_involution (u.2.2 i) (y.2.2 i)
  right_inv y := by
    refine Prod.ext (digestXor_involution u.1 y.1) (Prod.ext ?_ ?_)
    · funext i; exact sub_add_cancel (y.2.1 i) (u.2.1 i)
    · funext i; exact finXor_involution (u.2.2 i) (y.2.2 i)

/-- Canonical zero element of `ConcreteSpongeAns Digest K fslots slots width`. -/
def concreteY0 {K : Type} [Zero K] {fslots slots width : ℕ} :
    ConcreteSpongeAns Digest K fslots slots width :=
  (digestZero, (fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos width⟩))

/-- `concreteOpY u` maps `concreteY0` to `u` for every answer `u`. -/
theorem concreteOpY_y0 {K : Type} [AddGroup K] {fslots slots width : ℕ}
    (u : ConcreteSpongeAns Digest K fslots slots width) :
    concreteOpY u concreteY0 = u := by
  refine Prod.ext (digestXor_zero u.1) (Prod.ext ?_ ?_)
  · funext i; exact zero_add (u.2.1 i)
  · funext i; exact finXor_zero (u.2.2 i)

/-- `Fintype` instance for `Cryptix.CertiFRI.P3.Goldilocks` via canonical `UInt64` value. -/
noncomputable scoped instance instFintypeGoldilocksQrom : Fintype Goldilocks :=
  Fintype.ofInjective (fun a : Goldilocks => a.val) fun _ _ h => Goldilocks.ext h

/-- Coordinate equivalence for `Cryptix.CertiFRI.P3.GoldilocksExt3`. -/
def goldilocksExt3EquivQrom : Goldilocks × Goldilocks × Goldilocks ≃ GoldilocksExt3 where
  toFun t := ⟨t.1, t.2.1, t.2.2⟩
  invFun e := (e.c0, e.c1, e.c2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `Cryptix.CertiFRI.P3.GoldilocksExt3`. -/
noncomputable scoped instance instFintypeGoldilocksExt3Qrom : Fintype GoldilocksExt3 :=
  Fintype.ofEquiv _ goldilocksExt3EquivQrom

end ConcretePermOracle

/-! ## 4. Explicit Query-Domain Bounds & `CompInDomain` Discharge for `batchComp` -/

section CompInDomainDischarge

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-- Explicit computable upper bound on `(batchFirstMessage sys pre).length` for any covered
accepted batch of `(sys, B)`. -/
def pinnedFirstMsgMax (sys : System F D_dig) (B : Bounds) : ℕ :=
  (1 + 7 * sys.circuits.size) + 1 +
    (1 + B.shards * (2 * sys.circuits.size + 3 + B.claims * (1 + B.len))) +
    (1 + B.messages * (2 + B.len))

/-- Explicit computable upper bound on `(pinnedMessage pinned).length` for any accepted batch of
`(sys, B)` over an extension of degree `d`. -/
def pinnedMsgMax (sys : System F D_dig) (B : Bounds) (d : ℕ) : ℕ :=
  B.shards * (sys.circuits.size * (2 * maxWidthBound sys d))

/-- Explicit computable upper bound on the length of every sponge chunk absorbed by `batchComp`
for any covered accepted batch of `(sys, B)`. -/
def pinnedSpongeChunkMax (sys : System F D_dig) (B : Bounds) (d twoAdicity : ℕ) : ℕ :=
  pinnedFirstMsgMax sys B + pinnedMsgMax sys B d + (3 + sys.circuits.size) +
    (9 * sys.circuits.size * maxWidthBound sys d) + (2 + twoAdicity + sys.fri.finalPolyLen)

/-- Explicit computable upper bound on the size of every Merkle leaf row array hashed by
`batchComp` for any covered accepted batch of `sys`. -/
def pinnedSpongeRowMax (sys : System F D_dig) (d leafWidth : ℕ) : ℕ :=
  max (sys.circuits.size * maxWidthBound sys d) (2 ^ max 1 sys.fri.maxLogArity * leafWidth)

/-! ### 4A. Structural `CompInDomain` & `HashCompInRowBound` Lemmas -/

/-- Every `.other (.rows xs)` query issued by a hash-only computation `c` against `g` satisfies
`xs.size ≤ rowMax`. -/
def HashCompInRowBound (rowMax : ℕ) {α : Type*} :
    OracleComp (HashOnlyAnswer K D_dig) α →
      (∀ x, HashOnlyAnswer K D_dig x) → Prop
  | .pure _, _ => True
  | .queryBind (.chal _ m) _, _ => Empty.elim m
  | .queryBind (.other (.node _ _)) k, g =>
      HashCompInRowBound rowMax (k (g (.other (.node _ _)))) g
  | .queryBind (.other (.rows xs)) k, g =>
      xs.size ≤ rowMax ∧ HashCompInRowBound rowMax (k (g (.other (.rows xs)))) g

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem hashCompInRowBound_bind {rowMax : ℕ} {α β : Type*}
    {c : OracleComp (HashOnlyAnswer K D_dig) α}
    {k : α → OracleComp (HashOnlyAnswer K D_dig) β}
    {g : ∀ x, HashOnlyAnswer K D_dig x} :
    HashCompInRowBound rowMax (c.bind k) g ↔
      HashCompInRowBound rowMax c g ∧ HashCompInRowBound rowMax (k (c.run g)) g := by
  induction c with
  | pure v => simp [HashCompInRowBound, OracleComp.bind, OracleComp.run]
  | queryBind q cont ih =>
    cases q with
    | chal _ m => exact Empty.elim m
    | other hq =>
      cases hq with
      | rows xs => simp [HashCompInRowBound, OracleComp.bind, OracleComp.run, ih, and_assoc]
      | node a b => simp [HashCompInRowBound, OracleComp.bind, OracleComp.run, ih]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem compInDomain_mapHashToSponge {stepMax chunkMax rowMax : ℕ} {α : Type*}
    {c : OracleComp (HashOnlyAnswer K D_dig) α}
    {f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q}
    (h : HashCompInRowBound rowMax c (Cryptix.CertiFRI.Sponge.projHashFun f)) :
    CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
      (Cryptix.CertiFRI.Sponge.mapHashToSponge c) f := by
  induction c with
  | pure _ => trivial
  | queryBind q cont ih =>
    cases q with
    | chal _ m => exact Empty.elim m
    | other hq =>
      cases hq with
      | rows xs =>
        obtain ⟨hsz, hrest⟩ := h
        refine ⟨?_, ih _ hrest⟩
        simp only [concreteEncQuery, InSpongeQueryBound, hsz, ↓reduceDIte]; rfl
      | node a b =>
        refine ⟨?_, ih _ h⟩
        simp only [concreteEncQuery, InSpongeQueryBound, ↓reduceDIte]; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem hashCompInRowBound_mapM_oc {rowMax : ℕ} {α β : Type*}
    {g : α → OracleComp (HashOnlyAnswer K D_dig) β}
    {f : ∀ x, HashOnlyAnswer K D_dig x} {xs : List α}
    (h : ∀ a ∈ xs, HashCompInRowBound rowMax (g a) f) :
    HashCompInRowBound rowMax (mapM_oc g xs) f := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    rw [mapM_oc.eq_def, hashCompInRowBound_bind]
    refine ⟨h a List.mem_cons_self, ?_⟩
    rw [hashCompInRowBound_bind]
    exact ⟨ih fun b hb => h b (List.mem_cons_of_mem a hb), trivial⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem hashCompInRowBound_allM {rowMax : ℕ}
    {f : ∀ x, HashOnlyAnswer K D_dig x} {cs : List (OracleComp (HashOnlyAnswer K D_dig) Bool)}
    (h : ∀ c ∈ cs, HashCompInRowBound rowMax c f) :
    HashCompInRowBound rowMax (allM cs) f := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    rw [allM, hashCompInRowBound_bind]
    refine ⟨h c List.mem_cons_self, ?_⟩
    split_ifs
    · exact ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')
    · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem length_groupRows_le_of_widthsMatch {T : Type} :
    ∀ {dims : List Dimensions} {rows : List (Array T)} (h : ℕ),
      Merkle.widthsMatch dims rows = true →
      (Merkle.groupRows dims rows h).length ≤ (dims.map (·.width)).sum
  | [], [], _, _ => by simp [Merkle.groupRows]
  | [], _ :: _, _, hw => by simp [Merkle.widthsMatch] at hw
  | _ :: _, [], _, hw => by simp [Merkle.widthsMatch] at hw
  | d :: dims, row :: rows, h, hw => by
    simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq] at hw
    have ih := length_groupRows_le_of_widthsMatch h hw.2
    simp only [Merkle.groupRows, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.length_append, Array.length_toList, hw.1]
      omega
    · omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_groupDigestM {rowMax : ℕ} {dims : List Dimensions}
    {rows : List (Array K)} {h : ℕ} {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hw : Merkle.widthsMatch dims rows = true)
    (hsum : (dims.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax (groupDigestM (Msg := Empty) (Chal := fun _ => PUnit) dims rows h) g := by
  refine ⟨?_, trivial⟩
  simpa using (length_groupRows_le_of_widthsMatch h hw).trans hsum

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_parentM {rowMax : ℕ} (index : ℕ) (digest sibling : D_dig)
    (g : ∀ x, HashOnlyAnswer K D_dig x) :
    HashCompInRowBound rowMax
      (parentM (Msg := Empty) (Chal := fun _ => PUnit) (T := K) index digest sibling) g := by
  unfold parentM compressM
  by_cases h : index % 2 = 0 <;> simp [h, HashCompInRowBound, OracleComp.query]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_injectM {rowMax : ℕ} {dims : List Dimensions}
    {rows : List (Array K)} {h : ℕ} {digest : D_dig} {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hw : Merkle.widthsMatch dims rows = true)
    (hsum : (dims.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (injectM (Msg := Empty) (Chal := fun _ => PUnit) dims rows h digest) g := by
  unfold injectM
  split_ifs
  · rw [hashCompInRowBound_bind]
    exact ⟨hashCompInRowBound_groupDigestM hw hsum, trivial⟩
  · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_climbM {rowMax : ℕ} {dims : List Dimensions}
    {rows : List (Array K)} {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hw : Merkle.widthsMatch dims rows = true)
    (hsum : (dims.map (·.width)).sum ≤ rowMax) :
    ∀ (h index : ℕ) (digest : D_dig) (path : List D_dig),
      HashCompInRowBound rowMax
        (climbM (Msg := Empty) (Chal := fun _ => PUnit) dims rows h index digest path) g
  | _, _, _, [] => trivial
  | h, index, digest, sibling :: path => by
    simp only [climbM, hashCompInRowBound_bind]
    exact ⟨hashCompInRowBound_parentM index digest sibling g,
      hashCompInRowBound_injectM hw hsum,
      hashCompInRowBound_climbM hw hsum _ _ _ path⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `verifyOpeningsM` is unconditionally in `HashCompInRowBound rowMax` whenever the total matrix
width of `dims` is at most `rowMax` (`verifyOpeningM` checks `widthsMatch` before any query). -/
theorem hashCompInRowBound_verifyOpeningsM {rowMax : ℕ} {root : D_dig}
    {dims : Array Dimensions} {indices : Array ℕ} {openedRows : Array (Array (Array K))}
    {paths : Array (List D_dig)} {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hsum : (dims.toList.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (verifyOpeningsM (Msg := Empty) (Chal := fun _ => PUnit) root dims indices openedRows paths)
      g := by
  unfold verifyOpeningsM
  split_ifs
  · refine hashCompInRowBound_allM fun c hc => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
    unfold verifyQueryM
    cases indices[q]? <;> cases openedRows[q]? <;> cases paths[q]? <;> try trivial
    rename_i idx rows path
    dsimp only
    unfold verifyOpeningM
    split_ifs with hcond
    · simp only [Bool.and_eq_true] at hcond
      have hw : Merkle.widthsMatch dims.toList rows.toList = true := hcond.1.1.2
      rw [hashCompInRowBound_bind]
      refine ⟨hashCompInRowBound_groupDigestM hw hsum, ?_⟩
      rw [hashCompInRowBound_bind]
      exact ⟨hashCompInRowBound_climbM hw hsum _ _ _ _, trivial⟩
    · trivial
  · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_eraseRepsBy_sub {α : Type*} {r : α → α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.eraseRepsBy r) : x ∈ l := by
  have hloop : ∀ (a : α) (rest acc : List α),
      x ∈ List.eraseRepsBy.loop r a rest acc → x = a ∨ x ∈ rest ∨ x ∈ acc := by
    intro a rest
    induction rest generalizing a with
    | nil =>
      intro acc h
      simp only [List.eraseRepsBy.loop, List.mem_reverse, List.mem_cons] at h
      rcases h with rfl | hacc
      · exact .inl rfl
      · exact .inr (.inr hacc)
    | cons b bs ih =>
      intro acc h
      unfold List.eraseRepsBy.loop at h
      split at h
      · rcases ih a acc h with rfl | hbs | hacc
        · exact .inl rfl
        · exact .inr (.inl (List.mem_cons_of_mem b hbs))
        · exact .inr (.inr hacc)
      · rcases ih b (a :: acc) h with rfl | hbs | hacc
        · exact .inr (.inl List.mem_cons_self)
        · exact .inr (.inl (List.mem_cons_of_mem b hbs))
        · rcases List.mem_cons.mp hacc with rfl | hacc'
          · exact .inl rfl
          · exact .inr (.inr hacc')
  cases l with
  | nil => simp [List.eraseRepsBy] at hx
  | cons a rest =>
    rcases hloop a rest [] hx with rfl | hrest | hnil
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a hrest
    · cases hnil

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_nodeParentM {rowMax : ℕ} {dims : List Dimensions} {h : ℕ}
    {node : Cryptix.CertiFRI.P3.Pruned.Node K D_dig} {sibling : D_dig} {below : List (ℕ × List D_dig)}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hw : Merkle.widthsMatch dims node.rows = true)
    (hsum : (dims.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (nodeParentM (Msg := Empty) (Chal := fun _ => PUnit) dims h node sibling below) g := by
  simp only [nodeParentM, hashCompInRowBound_bind]
  exact ⟨hashCompInRowBound_parentM _ _ _ g, hashCompInRowBound_injectM hw hsum, trivial⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem ascend_preserves_widthsMatch {dims : List Dimensions} {h : ℕ}
    {g : ∀ x, HashOnlyAnswer K D_dig x} :
    ∀ (nodes : List (Cryptix.CertiFRI.P3.Pruned.Node K D_dig)) (supplied : List D_dig),
      (∀ n ∈ nodes, Merkle.widthsMatch dims n.rows = true) →
      ∀ {parents rem},
        (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h nodes supplied).run g =
          some (parents, rem) →
        ∀ p ∈ parents, Merkle.widthsMatch dims p.rows = true := by
  intro nodes
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | ind n ih =>
    intro supplied hwn parents rem heq
    cases nodes with
    | nil =>
      simp only [ascendM, run_pure, Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      intro p hp; cases hp
    | cons node rest =>
      cases rest with
      | nil =>
        cases supplied with
        | nil => simp [ascendM, run_pure] at heq
        | cons s ss =>
          simp only [ascendM, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          intro p hp
          rcases List.mem_singleton.mp hp with rfl
          simpa [nodeParentM, run_bind, run_pure] using hwn node List.mem_cons_self
      | cons next tail =>
        unfold ascendM at heq
        dsimp only at heq
        split_ifs at heq with heqi
        · rw [run_bind] at heq
          cases hrec : (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h tail supplied).run g
              with
          | none => simp [hrec, run_pure] at heq
          | some ps =>
            rw [hrec] at heq
            simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            have hih := ih tail.length (by simp only [List.length_cons] at hn; omega) tail rfl
              supplied (fun m hm => hwn m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) hrec
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · simpa [nodeParentM, run_bind, run_pure] using hwn node List.mem_cons_self
            · exact hih p hp'
        · cases supplied with
          | nil => simp [run_pure] at heq
          | cons s ss =>
            dsimp only at heq
            rw [run_bind] at heq
            cases hrec :
                (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h (next :: tail) ss).run g
                with
            | none => simp [hrec, run_pure] at heq
            | some ps =>
              rw [hrec] at heq
              simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at heq
              obtain ⟨rfl, _⟩ := heq
              have hih := ih (next :: tail).length (by simp only [List.length_cons] at hn ⊢; omega)
                (next :: tail) rfl ss (fun m hm => hwn m (List.mem_cons_of_mem _ hm)) hrec
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · simpa [nodeParentM, run_bind, run_pure] using hwn node List.mem_cons_self
              · exact hih p hp'

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_ascendM {rowMax : ℕ} {dims : List Dimensions} {h : ℕ}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hsum : (dims.map (·.width)).sum ≤ rowMax) :
    ∀ (nodes : List (Cryptix.CertiFRI.P3.Pruned.Node K D_dig)) (supplied : List D_dig),
      (∀ n ∈ nodes, Merkle.widthsMatch dims n.rows = true) →
      HashCompInRowBound rowMax
        (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h nodes supplied) g := by
  intro nodes
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | ind n ih =>
    intro supplied hwn
    cases nodes with
    | nil => trivial
    | cons node rest =>
      cases rest with
      | nil =>
        cases supplied with
        | nil => trivial
        | cons s ss =>
          unfold ascendM; dsimp only
          rw [hashCompInRowBound_bind]
          exact ⟨hashCompInRowBound_nodeParentM (hwn node List.mem_cons_self) hsum, trivial⟩
      | cons next tail =>
        unfold ascendM; dsimp only
        split_ifs
        · rw [hashCompInRowBound_bind]
          refine ⟨ih tail.length (by simp only [List.length_cons] at hn; omega) tail rfl supplied
            (fun m hm => hwn m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))), ?_⟩
          cases (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h tail supplied).run g with
          | none => trivial
          | some ps =>
            rw [hashCompInRowBound_bind]
            exact ⟨hashCompInRowBound_nodeParentM (hwn node List.mem_cons_self) hsum, trivial⟩
        · cases supplied with
          | nil => trivial
          | cons s ss =>
            dsimp only
            rw [hashCompInRowBound_bind]
            refine ⟨ih (next :: tail).length (by simp only [List.length_cons] at hn ⊢; omega)
              (next :: tail) rfl ss (fun m hm => hwn m (List.mem_cons_of_mem _ hm)), ?_⟩
            cases (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h (next :: tail) ss).run g
                with
            | none => trivial
            | some ps =>
              rw [hashCompInRowBound_bind]
              exact ⟨hashCompInRowBound_nodeParentM (hwn node List.mem_cons_self) hsum, trivial⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_walkM {rowMax : ℕ} {dims : List Dimensions}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hsum : (dims.map (·.width)).sum ≤ rowMax) :
    ∀ (h : ℕ) (nodes : List (Cryptix.CertiFRI.P3.Pruned.Node K D_dig)) (supplied : List D_dig),
      (∀ n ∈ nodes, Merkle.widthsMatch dims n.rows = true) →
      HashCompInRowBound rowMax
        (walkM (Msg := Empty) (Chal := fun _ => PUnit) dims h nodes supplied) g
  | 0, _, _, _ => trivial
  | h + 1, nodes, supplied, hwn => by
    rw [walkM.eq_def, hashCompInRowBound_bind]
    refine ⟨hashCompInRowBound_ascendM hsum nodes supplied hwn, ?_⟩
    cases hrec : (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims h nodes supplied).run g with
    | none => trivial
    | some ps =>
      dsimp only
      split_ifs
      · exact hashCompInRowBound_walkM hsum h ps.1 ps.2
          (ascend_preserves_widthsMatch nodes supplied hwn hrec)
      · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `restorePathsM` is in `HashCompInRowBound rowMax` whenever every opened row list satisfies
`widthsMatch` and total matrix width is at most `rowMax`. -/
theorem hashCompInRowBound_restorePathsM {rowMax : ℕ} {dims : Array Dimensions}
    {indices : Array ℕ} {openedRows : Array (Array (Array K))}
    {ppr : PrunedPaths D_dig} {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hw : ∀ r ∈ openedRows.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hsum : (dims.toList.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit) dims indices openedRows ppr) g := by
  unfold restorePathsM
  split_ifs
  · trivial
  · dsimp only
    set queries := indices.toList.zip (openedRows.toList.map (·.toList))
    set unique := (queries.mergeSort fun a b => a.1 ≤ b.1).eraseRepsBy fun a b => a.1 == b.1
    have hw_unique : ∀ p ∈ unique, Merkle.widthsMatch dims.toList p.2 = true := by
      intro p hp
      have hm1 := mem_eraseRepsBy_sub hp
      have hm2 := (List.mergeSort_perm queries (fun a b => a.1 ≤ b.1)).subset hm1
      have hm3 := List.of_mem_zip hm2
      obtain ⟨r, hr, hr_eq⟩ := List.mem_map.mp hm3.2
      rw [← hr_eq]
      exact hw r hr
    rw [hashCompInRowBound_bind]
    refine ⟨?_, ?_⟩
    · unfold leavesM
      refine hashCompInRowBound_mapM_oc fun p hp => ?_
      rw [hashCompInRowBound_bind]
      exact ⟨hashCompInRowBound_groupDigestM (hw_unique p hp) hsum, trivial⟩
    · split_ifs
      · rw [hashCompInRowBound_bind]
        refine ⟨hashCompInRowBound_walkM hsum _ _ _ ?_, ?_⟩
        · intro nd hnd
          have hrun : (leavesM (Msg := Empty) (Chal := fun _ => PUnit) dims.toList
              (Merkle.maxLogHeight dims.toList) queries).run g =
              Cryptix.CertiFRI.P3.Pruned.leaves (hasherOf g) dims.toList
                (Merkle.maxLogHeight dims.toList) queries := run_leavesM g _ _ _
          rw [hrun] at hnd
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hnd
          exact hw_unique p hp
        · split <;> trivial
      · trivial

/-! ### 4B. `CompInDomain` for `deriveSpongeSteps` and `deriveSpongeA` -/

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem length_mem_flatten_le {α : Type*} {ll : List (List α)} {l : List α}
    (hl : l ∈ ll) : l.length ≤ ll.flatten.length := by
  induction ll with
  | nil => cases hl
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hl with rfl | htl
    · omega
    · have := ih htl; omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_chunk_tagSpongeChunks {cs : List (RawMsg F EF D_dig)}
    {st : SpongeStarkMsg F EF D_dig} (hst : st ∈ tagSpongeChunks cs) :
    st.chunk ∈ cs := by
  induction cs with
  | nil => simp [tagSpongeChunks] at hst
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [tagSpongeChunks, List.mem_singleton] at hst
      subst hst; exact List.mem_cons_self
    | cons c' tl =>
      simp only [tagSpongeChunks, List.mem_cons] at hst
      rcases hst with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem c (ih htl)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem length_chunk_mem_splitToSponge {m : RawMsg F EF D_dig}
    {st : SpongeStarkMsg F EF D_dig} (hst : st ∈ splitToSponge m) :
    st.chunk.length ≤ m.length := by
  have hmem := mem_chunk_tagSpongeChunks hst
  have hle := length_mem_flatten_le hmem
  rwa [flatten_splitRawByDigest] at hle

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem run_len_deriveSpongeSteps
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (sc : SpongeChain F EF D_dig K fslots slots width)
    (steps : List (SpongeStarkMsg F EF D_dig)) :
    ((deriveSpongeSteps sc steps).run f).len = sc.len + steps.length := by
  induction steps generalizing sc with
  | nil => simp [deriveSpongeSteps, run_pure]
  | cons st rest ih =>
    simp only [deriveSpongeSteps, run_queryBind, List.length_cons]
    have h := ih ⟨sc.len + 1, sc.tr.snoc st (f (.chal sc.len sc.state st)).2,
      (f (.chal sc.len sc.state st)).1, (f (.chal sc.len sc.state st)).2⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem compInDomain_deriveSpongeSteps {stepMax chunkMax rowMax : ℕ}
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (sc : SpongeChain F EF D_dig K fslots slots width)
    (steps : List (SpongeStarkMsg F EF D_dig))
    (hstep : sc.len + steps.length ≤ stepMax)
    (hchunk : ∀ st ∈ steps, st.chunk.length ≤ chunkMax) :
    CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
      (deriveSpongeSteps sc steps) f := by
  induction steps generalizing sc with
  | nil => trivial
  | cons st rest ih =>
    simp only [deriveSpongeSteps]
    have hst_len : sc.len < stepMax := by simp only [List.length_cons] at hstep; omega
    have hst_ch : st.chunk.length ≤ chunkMax := hchunk st List.mem_cons_self
    refine ⟨by simp only [concreteEncQuery, InSpongeQueryBound, hst_len, hst_ch, and_self,
      ↓reduceDIte]; rfl, ?_⟩
    exact ih _ (by simp only [List.length_cons] at hstep ⊢; omega)
      (fun s hs => hchunk s (List.mem_cons_of_mem st hs))

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem run_len_deriveSpongeA (s₀ : D_dig)
    (next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig)
    (digCap : ℕ → ℕ)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q) :
    ∀ (k : ℕ) {sc tl},
      (deriveSpongeA s₀ next digCap k).run f = some (sc, tl) →
      sc.len ≤ deriveSpongeQueries digCap k
  | 0, sc, tl, h => by
    simp only [deriveSpongeA, run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [SpongeChain.init, deriveSpongeQueries]
  | k + 1, sc', tl', h => by
    simp only [deriveSpongeA, run_bind] at h
    cases hrec : (deriveSpongeA s₀ next digCap k).run f with
    | none => simp [hrec, run_pure] at h
    | some p =>
      rcases p with ⟨sc, tl⟩
      rw [hrec] at h
      dsimp only at h
      split_ifs at h with hcap
      · simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        have hih := run_len_deriveSpongeA s₀ next digCap f k hrec
        have hlen := run_len_deriveSpongeSteps f sc (splitToSponge (next k tl))
        have hsp := length_splitToSponge_le (next k tl)
        rw [deriveSpongeQueries, hlen]
        omega
      · simp [run_pure] at h

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- `deriveSpongeA` is in `CompInDomain` whenever `deriveSpongeQueries digCap k ≤ stepMax` and
every round message `next j t` has length at most `chunkMax`. -/
theorem compInDomain_deriveSpongeA {stepMax chunkMax rowMax : ℕ} (s₀ : D_dig)
    (next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig)
    (digCap : ℕ → ℕ)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q) :
    ∀ (k : ℕ),
      deriveSpongeQueries digCap k ≤ stepMax →
      (∀ j < k, ∀ t, (next j t).length ≤ chunkMax) →
      CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax)
        (deriveSpongeA s₀ next digCap k) f
  | 0, _, _ => trivial
  | k + 1, hstep, hmsg => by
    rw [deriveSpongeA, compInDomain_bind]
    have hstep_k : deriveSpongeQueries digCap k ≤ stepMax := by
      rw [deriveSpongeQueries] at hstep; omega
    refine ⟨compInDomain_deriveSpongeA s₀ next digCap f k hstep_k
      (fun j hj => hmsg j (Nat.lt_succ_of_lt hj)), ?_⟩
    cases hrec : (deriveSpongeA s₀ next digCap k).run f with
    | none => trivial
    | some p =>
      rcases p with ⟨sc, tl⟩
      dsimp only
      split_ifs with hcap
      · rw [compInDomain_bind]
        have hsc := run_len_deriveSpongeA s₀ next digCap f k hrec
        have hsp := length_splitToSponge_le (next k tl)
        rw [deriveSpongeQueries] at hstep
        refine ⟨compInDomain_deriveSpongeSteps f sc (splitToSponge (next k tl)) (by omega)
          fun st hst => (length_chunk_mem_splitToSponge hst).trans (hmsg k (Nat.lt_succ_self k) tl),
          trivial⟩
      · trivial

/-! ### 4C. Message Length & Row Width Bounds for Accepted Covered Batches -/

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (C : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ C) : (l.flatMap g).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_maxWidthBound_le (sys : System F D_dig) (d : ℕ) {ci : ℕ}
    (hci : ci < sys.circuits.size) :
    let c := sys.circuits.getD ci default
    c.mainWidth ≤ maxWidthBound sys d ∧
    c.stage2Width ≤ maxWidthBound sys d ∧
    c.quotientDegree * d ≤ maxWidthBound sys d ∧
    c.preprocessedWidth ≤ maxWidthBound sys d := by
  have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.le_max_left ..
      · exact (ih hrest).trans (Nat.le_max_right ..)
  dsimp only
  have hget : sys.circuits.getD ci default = sys.circuits[ci] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci]
  rw [hget]
  have hmem : sys.circuits[ci] ∈ sys.circuits.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hci)
  have hle :
      max (max sys.circuits[ci].mainWidth sys.circuits[ci].stage2Width)
        (max (sys.circuits[ci].quotientDegree * d) sys.circuits[ci].preprocessedWidth) ≤
      maxWidthBound sys d :=
    hfold _ _ (List.mem_map.mpr ⟨sys.circuits[ci], hmem, rfl⟩)
  omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem length_activeIndices_le (active : Array Bool) :
    (activeIndices active).length ≤ active.size := by
  unfold activeIndices
  exact (List.length_filter_le ..).trans (by simp)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_activeIndices_lt {active : Array Bool} {ci : ℕ}
    (h : ci ∈ activeIndices active) : ci < active.size := by
  unfold activeIndices at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem length_batchFirstMessage_le (sys : System F D_dig) (B : Bounds)
    (pre : BatchPreamble F D_dig)
    (hsh : pre.headers.size ≤ B.shards)
    (hclaims : ∀ h ∈ pre.headers, h.claims.size ≤ B.claims ∧ ∀ c ∈ h.claims, c.size ≤ B.len)
    (hmsgs : pre.messages.size ≤ B.messages)
    (hmsglen : ∀ m ∈ pre.messages, m.args.size ≤ B.len)
    (hhdr : ∀ h ∈ pre.headers, h.active.size = sys.circuits.size ∧
      h.logDegrees.size ≤ sys.circuits.size) :
    (batchFirstMessage (EF := EF) sys pre).length ≤ pinnedFirstMsgMax sys B := by
  unfold batchFirstMessage pinnedFirstMsgMax
  have hshape_len : (shapeMessage (EF := EF) sys).length = 1 + 7 * sys.circuits.size := by
    unfold shapeMessage
    simp only [List.length_cons, List.length_nil, List.length_flatMap]
    have h7 : ∀ l : List (Circuit F), (l.map fun _ => 7).sum = 7 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    simpa [Array.length_toList] using congrArg (· + 1) (h7 sys.circuits.toList) |>.trans (by
      rw [Array.length_toList]; omega)
  have hfix_len : (fixedMessage (EF := EF) sys).length ≤ 1 := by
    unfold fixedMessage; cases sys.preprocessedCommit <;> simp
  have hhdr_len :
      (pre.headers.toList.flatMap fun h =>
        activeMessage h.active ++ [.digest h.stage1Commit]
          ++ observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat
          ++ claimsMessage (EF := EF) h.claims).length ≤
      B.shards * (2 * sys.circuits.size + 3 + B.claims * (1 + B.len)) := by
    refine (length_flatMap_le _ _ _ fun h hh => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hsh))
    have hh' : h ∈ pre.headers := Array.mem_toList_iff.mp hh
    obtain ⟨hact, hld⟩ := hhdr h hh'
    obtain ⟨hclsz, hcllen⟩ := hclaims h hh'
    have hclm : (claimsMessage (EF := EF) (D := D_dig) h.claims).length ≤ 1 + B.claims * (1 + B.len) := by
      unfold claimsMessage
      simp only [List.length_cons]
      have hfm := length_flatMap_le h.claims.toList
        (fun c => observeNat c.size :: c.toList.map (Observation.base (EF := EF) (D := D_dig)))
        (1 + B.len) fun c hc => by
          have := hcllen c (Array.mem_toList_iff.mp hc)
          simp only [List.length_cons, List.length_map, Array.length_toList]; omega
      have hmul : h.claims.toList.length * (1 + B.len) ≤ B.claims * (1 + B.len) :=
        Nat.mul_le_mul_right _ (by simpa using hclsz)
      omega
    simp only [List.length_append, activeMessage, List.length_map, List.length_cons,
      List.length_nil, Array.length_toList]
    omega
  have hmsg_len :
      (pre.messages.toList.flatMap fun m =>
        observeNat m.args.size :: m.args.toList.map (Observation.base (EF := EF) (D := D_dig)) ++
          [.base m.multiplicity]).length ≤
      B.messages * (2 + B.len) := by
    refine (length_flatMap_le _ _ _ fun m hm => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hmsgs))
    have := hmsglen m (Array.mem_toList_iff.mp hm)
    simp only [List.length_append, List.length_cons, List.length_map, List.length_nil,
      Array.length_toList]
    omega
  simp only [List.length_append, List.length_cons]
  omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
theorem length_pinnedMessage_le (sys : System F D_dig) (B : Bounds) (d : ℕ)
    (pre : BatchPreamble F D_dig) (pinned : Array (Array (Array EF)))
    (hsh : pre.headers.size ≤ B.shards)
    (hpins : pinsOk sys pre pinned = true)
    (hact : ∀ h ∈ pre.headers, h.active.size = sys.circuits.size) :
    (pinnedMessage (F := F) (D := D_dig) pinned).length ≤ pinnedMsgMax sys B d := by
  simp only [pinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpins
  obtain ⟨hpsz, hzip⟩ := hpins
  unfold pinnedMessage pinnedMsgMax
  refine (length_flatMap_le _ _ (sys.circuits.size * (2 * maxWidthBound sys d)) fun sh hsh_mem => ?_).trans
    (Nat.mul_le_mul_right _ (by rw [Array.length_toList, hpsz]; exact hsh))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hsh_mem
  have hi_hdr : i < pre.headers.size := by rw [← hpsz]; simpa using hi
  have hmem_zip : (pre.headers[i], pinned[i]'(by simpa using hi)) ∈
      pre.headers.toList.zip pinned.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi_hdr, hpsz], by simp⟩
  have hsp := hzip _ hmem_zip
  simp only [shardPinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
  obtain ⟨hshsz, hrows⟩ := hsp
  have hact_le : (activeIndices pre.headers[i].active).length ≤ sys.circuits.size :=
    (length_activeIndices_le _).trans (hact _ (Array.getElem_mem hi_hdr)).le
  refine (length_flatMap_le _ _ (2 * maxWidthBound sys d) fun row hrow => ?_).trans
    (Nat.mul_le_mul_right _ (by rw [Array.length_toList, Array.getElem_toList, hshsz]; exact hact_le))
  obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hpos_act : pos < (activeIndices pre.headers[i].active).length := by
    rw [← hshsz]; simpa using hpos
  have hmem_idx : ((activeIndices pre.headers[i].active)[pos], pos) ∈
      (activeIndices pre.headers[i].active).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hpos_act]
  have hr := hrows _ hmem_idx
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hpos),
    Option.getD_some] at hr
  have hci_lt : (activeIndices pre.headers[i].active)[pos] < sys.circuits.size := by
    rw [← hact _ (Array.getElem_mem hi_hdr)]
    exact mem_activeIndices_lt (List.getElem_mem hpos_act)
  have hpw : pinnedWidth sys (activeIndices pre.headers[i].active)[pos] ≤ 2 * maxWidthBound sys d := by
    unfold pinnedWidth pinnedFixedWidth
    have hmw := mem_maxWidthBound_le sys d hci_lt
    have hget : sys.circuits.getInternal (activeIndices pre.headers[i].active)[pos] hci_lt =
        sys.circuits.getD (activeIndices pre.headers[i].active)[pos] default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci_lt]
    split_ifs <;> simp only [hget] <;> omega
  simp only [List.length_map, Array.length_toList, Array.getElem_toList]
  omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem claimValues_size_eq_of_widthsUniform {claims : Array (CommitmentOpening EF D_dig)}
    (hwu : widthsUniform claims = true) :
    (claimValues claims).size =
      ((claimShape claims).flatten.map fun ms => ms.numPoints * ms.width).sum := by
  simp only [widthsUniform, Array.all_eq_true] at hwu
  unfold claimValues claimShape
  rw [List.size_toArray, List.length_flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
  have hlist : ∀ (cs : List (CommitmentOpening EF D_dig)),
      (∀ c ∈ cs, ∀ m ∈ c.matrices.toList, ∀ p ∈ m.points.toList, p.values.size = claimedWidth m) →
      (cs.map fun c => (c.matrices.toList.flatMap fun m =>
        m.points.toList.flatMap (·.values.toList)).length).sum =
      (cs.map fun c => (c.matrices.toList.map fun m => m.points.size * claimedWidth m).sum).sum := by
    intro cs hcs
    congr 1
    refine List.map_congr_left fun c hc => ?_
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [List.length_flatMap]
    have hpts : ∀ (ps : List (PointOpening EF)),
        (∀ p ∈ ps, p.values.size = claimedWidth m) →
        (ps.map fun p => p.values.size).sum = ps.length * claimedWidth m := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [hps p List.mem_cons_self, ih fun q hq => hps q (List.mem_cons_of_mem p hq)]
        omega
    simpa [Array.length_toList] using hpts m.points.toList (hcs c hc m hm)
  exact hlist claims.toList fun c hc m hm p hp => by
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    have hic' : ic < claims.size := by simpa using hic
    obtain ⟨im, him, rfl⟩ := List.mem_iff_getElem.mp hm
    have him' : im < claims[ic].matrices.size := by simpa using him
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp
    have hip' : ip < claims[ic].matrices[im].points.size := by simpa using hip
    exact beq_iff_eq.mp (hwu ic hic' im him' ip hip')

omit [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem claimValues_openingClaimsPinned_indep {InputProof CommitProof : Type}
    (sys : System F D_dig) (proof : Proof F EF D_dig InputProof CommitProof)
    (ζ₁ z0₁ ζ₂ z0₂ : EF) (pins : Array (Array EF)) :
    claimValues (openingClaimsPinned sys proof ζ₁ z0₁ pins) =
      claimValues (openingClaimsPinned sys proof ζ₂ z0₂ pins) := by
  have hmo : ∀ (k : ℕ) (pts₁ pts₂ : List EF) (rows : Array (Array EF)),
      pts₁.length = pts₂.length →
      (matrixOpening k pts₁ rows).points.toList.flatMap (·.values.toList) =
        (matrixOpening k pts₂ rows).points.toList.flatMap (·.values.toList) := by
    intro k pts₁ pts₂ rows hlen
    unfold matrixOpening
    simp only [List.flatMap_map]
    have hzip : ∀ (l₁ l₂ : List EF) (rs : List (Array EF)),
        l₁.length = l₂.length →
        (l₁.zip rs).flatMap (fun pr => pr.2.toList) = (l₂.zip rs).flatMap (fun pr => pr.2.toList) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ rs hl
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at hl
      | cons a l₁ ih =>
        intro l₂ rs hl
        cases l₂ with
        | nil => simp at hl
        | cons b l₂ =>
          cases rs with
          | nil => rfl
          | cons r rs =>
            simp only [List.zip_cons_cons, List.flatMap_cons]
            rw [ih l₂ rs (Nat.succ.inj hl)]
    exact hzip pts₁ pts₂ rows.toList hlen
  have hfm : ∀ {α β γ : Type _} (l : List α) (f₁ f₂ : α → Option β) (g : β → List γ),
      (∀ a ∈ l, (f₁ a).map g = (f₂ a).map g) →
      (l.filterMap f₁).flatMap g = (l.filterMap f₂).flatMap g := by
    intro α β γ l f₁ f₂ g h
    induction l with
    | nil => rfl
    | cons a rest ih =>
      have ha := h a List.mem_cons_self
      have hrest := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      simp only [List.filterMap_cons]
      cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp [h1, h2] at ha ⊢
      · exact hrest
      · rw [ha, hrest]
  unfold claimValues openingClaimsPinned
  congr 1
  simp only [Array.toList_append, List.flatMap_append]
  congr 1
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    · simp only [List.flatMap_map]
      refine List.flatMap_congr fun p _ => hmo _ _ _ _ rfl
    · congr 1
      · simp only [List.flatMap_map]
        refine List.flatMap_congr fun p _ => hmo _ _ _ _ rfl
      · simp only [List.flatMap_map]
        refine List.flatMap_congr fun p _ => hmo _ _ _ _ rfl
  · cases sys.preprocessedCommit with
    | none => rfl
    | some c =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine hfm _ _ _ _ fun ci _ => ?_
      split_ifs
      · rfl
      · cases (activeIndices proof.active).idxOf? ci with
        | none => exact congrArg some (hmo _ _ _ _ rfl)
        | some pos => exact congrArg some (hmo _ _ _ _ rfl)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem starkShapePinned_bounds (sys : System F D_dig) (d : ℕ)
    (active : Array Bool) (logDegrees : Array ℕ) (hact : active.size = sys.circuits.size) :
    let shape := starkShapePinned sys d active logDegrees
    (∀ b : Fin shape.length,
      ((batchDims sys.fri.logBlowup (shape.getD b.val [])).toList.map (·.width)).sum ≤
        sys.circuits.size * maxWidthBound sys d) ∧
    ((shape.flatten.map fun ms => ms.numPoints * ms.width).sum ≤
      9 * sys.circuits.size * maxWidthBound sys d) := by
  have hact_le : (activeIndices active).length ≤ sys.circuits.size :=
    (length_activeIndices_le active).trans hact.le
  have hsum_le : ∀ (l : List MatrixShape) (C : ℕ), (∀ m ∈ l, m.width ≤ C) →
      (l.map (·.width)).sum ≤ l.length * C := by
    intro l C hC
    induction l with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hC m List.mem_cons_self
      have h2 := ih fun m' hm' => hC m' (List.mem_cons_of_mem m hm')
      omega
  have hsum_pw_le : ∀ (l : List MatrixShape) (P W : ℕ),
      (∀ m ∈ l, m.numPoints ≤ P ∧ m.width ≤ W) →
      (l.map fun m => m.numPoints * m.width).sum ≤ l.length * (P * W) := by
    intro l P W hPW
    induction l with
    | nil => simp
    | cons m rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ⟨hp, hw⟩ := hPW m List.mem_cons_self
      have h1 : m.numPoints * m.width ≤ P * W := Nat.mul_le_mul hp hw
      have h2 := ih fun m' hm' => hPW m' (List.mem_cons_of_mem m hm')
      omega
  have htr_len : ∀ (w : ℕ → ℕ) (np : ℕ),
      (traceShapes (activeIndices active) logDegrees w np).length ≤ sys.circuits.size := by
    intro w np
    simp only [traceShapes, List.length_map, List.length_zipIdx]
    exact hact_le
  have htr_mem : ∀ (w : ℕ → ℕ) (np : ℕ) (m : MatrixShape),
      m ∈ traceShapes (activeIndices active) logDegrees w np →
      ∃ ci, ci < sys.circuits.size ∧ m.width = w ci ∧ m.numPoints = np := by
    intro w np m hm
    obtain ⟨⟨ci, pos⟩, hmem, rfl⟩ := List.mem_map.mp hm
    have hci : ci ∈ activeIndices active := by
      have := List.mem_zipIdx_iff_getElem?.mp hmem
      have hpos : pos < (activeIndices active).length := by
        cases hget : (activeIndices active)[pos]? with
        | none => simp [hget] at this
        | some v => exact (List.getElem?_eq_some_iff.mp hget).1
      have hval : (activeIndices active)[pos] = ci := by
        rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at this
        exact this
      rw [← hval]
      exact List.getElem_mem hpos
    exact ⟨ci, hact ▸ mem_activeIndices_lt hci, rfl, rfl⟩
  have hfix_len : (fixedShapesPinned sys (activeIndices active) logDegrees).length ≤
      sys.circuits.size := by
    unfold fixedShapesPinned
    exact (List.length_filterMap_le ..).trans (by simp)
  have hfix_mem : ∀ m ∈ fixedShapesPinned sys (activeIndices active) logDegrees,
      ∃ ci, ci < sys.circuits.size ∧
        m.width = (sys.circuits.getD ci default).preprocessedWidth ∧ m.numPoints ≤ 3 := by
    intro m hm
    obtain ⟨ci, hci_mem, hci⟩ := List.mem_filterMap.mp hm
    have hci_lt : ci < sys.circuits.size := List.mem_range.mp hci_mem
    split at hci
    · cases hci
    · split at hci <;> (
        simp only [Option.some.injEq] at hci
        subst hci
        have hget : sys.circuits.getInternal ci hci_lt = sys.circuits.getD ci default := by
          simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci_lt]
        exact ⟨ci, hci_lt, by dsimp only; rw [hget], by dsimp only; omega⟩)
  have h0_w : ∀ m ∈ traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).mainWidth) 3,
      m.numPoints ≤ 3 ∧ m.width ≤ maxWidthBound sys d := fun m hm => by
    obtain ⟨ci, hci, hw, hp⟩ := htr_mem _ _ m hm
    exact ⟨hp.le, hw ▸ (mem_maxWidthBound_le sys d hci).1⟩
  have h1_w : ∀ m ∈ traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).stage2Width) 2,
      m.numPoints ≤ 2 ∧ m.width ≤ maxWidthBound sys d := fun m hm => by
    obtain ⟨ci, hci, hw, hp⟩ := htr_mem _ _ m hm
    exact ⟨hp.le, hw ▸ (mem_maxWidthBound_le sys d hci).2.1⟩
  have h2_w : ∀ m ∈ traceShapes (activeIndices active) logDegrees
      (fun ci => (sys.circuits.getD ci default).quotientDegree * d) 1,
      m.numPoints ≤ 1 ∧ m.width ≤ maxWidthBound sys d := fun m hm => by
    obtain ⟨ci, hci, hw, hp⟩ := htr_mem _ _ m hm
    exact ⟨hp.le, hw ▸ (mem_maxWidthBound_le sys d hci).2.2.1⟩
  have h3_w : ∀ m ∈ fixedShapesPinned sys (activeIndices active) logDegrees,
      m.numPoints ≤ 3 ∧ m.width ≤ maxWidthBound sys d := fun m hm => by
    obtain ⟨ci, hci, hw, hp⟩ := hfix_mem m hm
    exact ⟨hp, hw ▸ (mem_maxWidthBound_le sys d hci).2.2.2⟩
  dsimp only
  constructor
  · intro ⟨b, hb⟩
    dsimp only
    have hbd : ∀ (mats : List MatrixShape),
        ((batchDims sys.fri.logBlowup mats).toList.map (·.width)).sum = (mats.map (·.width)).sum := by
      intro mats; simp [batchDims, List.map_map, Function.comp_def]
    rw [hbd]
    unfold starkShapePinned at hb ⊢
    revert hb
    cases hpc : sys.preprocessedCommit with
    | none =>
      intro hb
      simp only [List.append_nil, List.length_cons, List.length_nil] at hb ⊢
      rcases b with _ | _ | _ | b'
      · exact (hsum_le _ _ fun m hm => (h0_w m hm).2).trans (Nat.mul_le_mul_right _ (htr_len _ _))
      · exact (hsum_le _ _ fun m hm => (h1_w m hm).2).trans (Nat.mul_le_mul_right _ (htr_len _ _))
      · exact (hsum_le _ _ fun m hm => (h2_w m hm).2).trans (Nat.mul_le_mul_right _ (htr_len _ _))
      · omega
    | some _ =>
      intro hb
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hb ⊢
      rcases b with _ | _ | _ | _ | b'
      · exact (hsum_le _ _ fun m hm => (h0_w m hm).2).trans (Nat.mul_le_mul_right _ (htr_len _ _))
      · exact (hsum_le _ _ fun m hm => (h1_w m hm).2).trans (Nat.mul_le_mul_right _ (htr_len _ _))
      · exact (hsum_le _ _ fun m hm => (h2_w m hm).2).trans (Nat.mul_le_mul_right _ (htr_len _ _))
      · exact (hsum_le _ _ fun m hm => (h3_w m hm).2).trans (Nat.mul_le_mul_right _ hfix_len)
      · omega
  · have hs0 := (hsum_pw_le _ 3 _ h0_w).trans (Nat.mul_le_mul_right _ (htr_len _ _))
    have hs1 := (hsum_pw_le _ 2 _ h1_w).trans (Nat.mul_le_mul_right _ (htr_len _ _))
    have hs2 := (hsum_pw_le _ 1 _ h2_w).trans (Nat.mul_le_mul_right _ (htr_len _ _))
    have hs3 := (hsum_pw_le _ 3 _ h3_w).trans (Nat.mul_le_mul_right _ hfix_len)
    have hmul9 :
        sys.circuits.size * (3 * maxWidthBound sys d) +
        sys.circuits.size * (2 * maxWidthBound sys d) +
        sys.circuits.size * (1 * maxWidthBound sys d) +
        sys.circuits.size * (3 * maxWidthBound sys d) =
        9 * sys.circuits.size * maxWidthBound sys d := by ring
    unfold starkShapePinned
    cases sys.preprocessedCommit with
    | none =>
      simp only [List.append_nil, List.flatten_cons, List.flatten_nil, List.map_append,
        List.sum_append]
      have h0le : 0 ≤ sys.circuits.size * (3 * maxWidthBound sys d) := Nat.zero_le _
      linarith
    | some _ =>
      simp only [List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
        List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero]
      linarith

omit [DecidableEq K] [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem widthsMatch_inputRows_of_inputChecks
    (M : StarkModel F EF K) (sys : System F D_dig)
    (H : MerkleHasher K D_dig)
    (shape : ClaimShape) (coms : Array D_dig)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (indices : Array ℕ)
    (_hidxSz : indices.size = sys.fri.numQueries)
    (hin : Fri.inputChecks (prunedMmcs (inputHasher M.toFieldModel H)) sys.fri shape coms
      pproof.openingProof.inputOpenings indices = true)
    (b : Fin shape.length) (k : Fin sys.fri.numQueries) :
    Merkle.widthsMatch (batchDims sys.fri.logBlowup (shape.getD b.val [])).toList
      (((queryRows (pproof.withPaths #[] #[]).openingProof k.val).getD b.val #[]).map
        (·.map M.base.toModel)).toList = true := by
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hin
  have hb := hin b.val b.isLt
  split at hb
  · next root o hroot ho =>
    obtain ⟨paths, _, hver⟩ := prunedMmcs_accepts hb
    simp only [Merkle.verifyOpenings, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hver
    obtain ⟨⟨hrowsSz, hpathsSz⟩, hall⟩ := hver
    have hk_idx' : k.val < (Array.ofFn (n := sys.fri.numQueries) fun t =>
        indices.getD t.val 0 >>> (logMaxHeight sys.fri.logBlowup shape -
          Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b.val [])).toList)).size := by
      simp [k.isLt]
    have hk_rows : k.val < o.openedValues.size := by rw [hrowsSz]; exact hk_idx'
    have hk_paths : k.val < paths.size := by rw [hpathsSz]; exact hk_idx'
    have hqk := hall k.val hk_idx'
    simp only [Array.getElem?_eq_getElem hk_idx', Array.getElem?_eq_getElem hk_rows,
      Array.getElem?_eq_getElem hk_paths] at hqk
    have hwmF := (Merkle.verifyOpening_eq_true hqk).1
    have hrow_eq : (queryRows (pproof.withPaths #[] #[]).openingProof k.val).getD b.val #[] =
        o.openedValues[k.val] := by
      have ho' : pproof.openingProof.inputOpenings[b.val]? =
          some (⟨o.openedValues, o.openingProof⟩ : BatchOpening F (PrunedPaths D_dig)) := ho
      simp only [queryRows, Proof.withPaths, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_mapIdx, ho', Option.map_some, Option.getD_some,
        Array.getElem?_eq_getElem hk_rows]
    rw [hrow_eq]
    have hwm_map : ∀ (ds : List Dimensions) (rs : List (Array F)),
        Merkle.widthsMatch ds rs = true →
        Merkle.widthsMatch ds (rs.map (·.map M.base.toModel)) = true := by
      intro ds
      induction ds with
      | nil => intro rs h; cases rs <;> (simp [Merkle.widthsMatch] at h ⊢)
      | cons d ds ih =>
        intro rs h
        cases rs with
        | nil => simp [Merkle.widthsMatch] at h
        | cons r rs =>
          simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq, List.map_cons,
            Array.size_map] at h ⊢
          exact ⟨h.1, ih rs h.2⟩
    simpa [Array.toList_map] using hwm_map _ _ hwmF
  · simp at hb

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_bind_of {rowMax : ℕ} {α β : Type*}
    {c : OracleComp (HashOnlyAnswer K D_dig) α}
    {k : α → OracleComp (HashOnlyAnswer K D_dig) β}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (hc : HashCompInRowBound rowMax c g)
    (hk : ∀ x, HashCompInRowBound rowMax (k x) g) :
    HashCompInRowBound rowMax (c.bind k) g :=
  hashCompInRowBound_bind.mpr ⟨hc, hk _⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem compInDomain_bind_of {stepMax chunkMax rowMax : ℕ} {α β : Type*}
    {c : OracleComp (STAnsSponge F EF D_dig K fslots slots width) α}
    {k : α → OracleComp (STAnsSponge F EF D_dig K fslots slots width) β}
    {f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q}
    (hc : CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax) c f)
    (hk : ∀ x, CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax) (k x) f) :
    CompInDomain (concreteEncQuery F EF D_dig K stepMax chunkMax rowMax) (c.bind k) f :=
  compInDomain_bind.mpr ⟨hc, hk _⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_verifyWithTensor {rowMax : ℕ}
    (P : Compiled.Params K) (W M_o : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M_o × Fin W)
    (pf : Compiled.Proof K D_dig P.batches P.queries) (msg : ℕ → Compiled.Msg K D_dig P.batches)
    (r : TensorChal K W M_o) (β : ℕ → K) (index : Fin P.queries → ℕ)
    (g : ∀ x, HashOnlyAnswer K D_dig x)
    (hdims : ∀ b : Fin P.batches, ((P.dims b).toList.map (·.width)).sum ≤ rowMax)
    (hcom : ∀ i < P.rounds, ((P.commitDims i).toList.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W M_o coord pf msg r β index) g := by
  unfold Compiled.Params.verifyWithTensor
  rw [hashCompInRowBound_bind]
  refine ⟨hashCompInRowBound_allM fun c hc => ?_, ?_⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact hashCompInRowBound_verifyOpeningsM (hdims b)
  · split_ifs
    · refine hashCompInRowBound_allM fun c hc => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact hashCompInRowBound_verifyOpeningsM (hcom i (List.mem_range.mp hi))
    · trivial

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem mem_toList_ofFn {α : Type*} {n : ℕ} {f : Fin n → α} {a : α}
    (h : a ∈ (Array.ofFn f).toList) : ∃ k : Fin n, f k = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hi' : i < n := by simpa using hi
  exact ⟨⟨i, hi'⟩, by simp⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem widthsMatch_commitRowTensorMulti (P : Compiled.MultiParams K) (W M_o : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M_o × Fin W)
    (pf : Compiled.MultiProof K D_dig P.batches P.queries) (msg0 : Compiled.Msg K D_dig P.batches)
    (r : TensorChal K W M_o) (β : ℕ → K) (idx : ℕ) (k : Fin P.queries) (i : ℕ) :
    Merkle.widthsMatch (P.commitDims i).toList
      #[P.encRow (P.commitRowTensor W M_o coord pf msg0 r β idx k i)].toList = true := by
  simp only [Compiled.MultiParams.commitDims, List.toList_toArray, Merkle.widthsMatch,
    Bool.and_true, beq_iff_eq, Compiled.MultiParams.encRow,
    Compiled.size_encRow P.leafEnc_size, Compiled.MultiParams.commitRowTensor,
    Compiled.placeRowMultiM, Array.size_ofFn, Nat.mul_comm]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_verifyWithTensorMulti {rowMax : ℕ}
    (P : Compiled.MultiParams K) (W M_o : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M_o × Fin W)
    (pf : Compiled.MultiProof K D_dig P.batches P.queries) (msg : ℕ → Compiled.Msg K D_dig P.batches)
    (r : TensorChal K W M_o) (β : ℕ → K) (index : Fin P.queries → ℕ)
    (g : ∀ x, HashOnlyAnswer K D_dig x)
    (hdims : ∀ b : Fin P.batches, ((P.dims b).toList.map (·.width)).sum ≤ rowMax)
    (hcom : ∀ i < P.rounds, ((P.commitDims i).toList.map (·.width)).sum ≤ rowMax) :
    HashCompInRowBound rowMax
      (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W M_o coord pf msg r β index) g := by
  unfold Compiled.MultiParams.verifyWithTensor
  rw [hashCompInRowBound_bind]
  refine ⟨hashCompInRowBound_allM fun c hc => ?_, ?_⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact hashCompInRowBound_verifyOpeningsM (hdims b)
  · split_ifs
    · refine hashCompInRowBound_allM fun c hc => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact hashCompInRowBound_verifyOpeningsM (hcom i (List.mem_range.mp hi))
    · trivial

omit [DecidableEq F] [DecidableEq EF] in
/-- `CompInDomain` discharge for a single accepted binary-FRI shard. -/
private theorem compInDomain_shardCompBin_of_accepts
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (hfixed : sys.FixedOk)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : m0.length ≤ pinnedFirstMsgMax sys B)
    (hpm : pm.length ≤ pinnedMsgMax sys B M.extData.d)
    (hmid : mid.length ≤ 1)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hcheck : checkAfterChallengesPinned false
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    CompInDomain
      (concreteEncQuery F EF D_dig K
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeRowMax sys M.extData.d M.leafWidth))
      (shardCompPinnedBinSponge s₀ M sys B pproof m0 pm mid pins) f := by
  set stepMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  set chunkMax := pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F))
  set rowMax := pinnedSpongeRowMax sys M.extData.d M.leafWidth
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  have hact_sz : pproof.active.size = sys.circuits.size := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.2
  have hacc_sz : pproof.intermediateAccumulators.size ≤ sys.circuits.size := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2.symm ▸ (length_activeIndices_le pproof.active).trans hact_sz.le
  obtain ⟨hdims_sum, hcv_sum⟩ := starkShapePinned_bounds sys M.extData.d pproof.active
    pproof.logDegrees hact_sz
  set mc := mainChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) s pproof
  set claims := openingClaimsPinned sys pproof mc.zeta z0 pins
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaimsPinned sys pproof hshape hfixed mc.zeta z0 pins hpins, ← M.degree_eq]
  unfold shardCompPinnedBinSponge
  by_cases htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)
  · rw [dite_eq_left htwo]
    dsimp only
    set P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte,
      verifyClaimsFromTensor, verifyFromTensor] at hcheck
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, ⟨hwu, hfs_c, hvt⟩⟩, _⟩ := hcheck
    have hfs : Fri.shapeOk (F := F) sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true := by
      dsimp only [prunedMmcs] at hfs_c
      rwa [hsh] at hfs_c
    have hfp_sz : pproof.openingProof.finalPoly.size = sys.fri.finalPolyLen := by
      have h := hfs
      simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.2
    have hwu' : widthsUniform claims = true := hwu
    have hcv_le : ∀ ζ' z0', (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
        ζ' z0' pins)).size ≤ 9 * sys.circuits.size * maxWidthBound sys M.extData.d := by
      intro ζ' z0'
      have heq1 : claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[]) ζ' z0' pins) =
          claimValues (openingClaimsPinned sys pproof ζ' z0' pins) := rfl
      rw [heq1, claimValues_openingClaimsPinned_indep sys pproof ζ' z0' mc.zeta z0 pins,
        claimValues_size_eq_of_widthsUniform hwu', hsh]
      exact hcv_sum
    have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
    have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤ stepMax :=
      deriveSpongeQueries_mono _ (by omega)
    have hnext_le : ∀ j < 5 + (P.rounds + 2), ∀ t,
        (nextMsgPinned (fslots := fslots) (slots := slots) (width := width) false
          M sys (pproof.withPaths #[] #[]) m0 pm mid pins j t).length ≤ chunkMax := by
      intro j hj t
      rcases j with _ | _ | _ | _ | _ | _ | j'
      · exact hm0.trans (by unfold chunkMax pinnedSpongeChunkMax; omega)
      · exact hpm.trans (by unfold chunkMax pinnedSpongeChunkMax; omega)
      · simp only [nextMsgPinned, List.length_cons, List.length_nil]
        unfold chunkMax pinnedSpongeChunkMax; omega
      · simp only [nextMsgPinned, secondMessage, Proof.withPaths, List.length_cons,
          List.length_append, List.length_map, Array.length_toList]
        unfold chunkMax pinnedSpongeChunkMax; omega
      · simp only [nextMsgPinned, List.length_cons, List.length_nil]
        unfold chunkMax pinnedSpongeChunkMax; omega
      · simp only [nextMsgPinned, List.length_map, Array.length_toList]
        exact (hcv_le _ _).trans (by unfold chunkMax pinnedSpongeChunkMax; omega)
      · simp only [nextMsgPinned, pinnedTailMsg, Bool.cond_false, messages, Proof.withPaths,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        by_cases hjr : j' + 1 ≤ numRounds sys.fri
            (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        · simp only [hjr, ↓reduceIte, List.length_cons]
          by_cases hcp : sys.fri.commitPowBits = 0
          · simp only [hcp, ↓reduceIte, List.length_nil]
            unfold chunkMax pinnedSpongeChunkMax; omega
          · simp only [hcp, ↓reduceIte, List.length_cons, List.length_nil]
            unfold chunkMax pinnedSpongeChunkMax; omega
        · simp only [hjr, ↓reduceIte, List.length_append, finalMessage,
            List.length_map, List.length_replicate, Array.length_toList]
          have hnr : numRounds sys.fri
              (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) = P.rounds := rfl
          by_cases hqp : sys.fri.queryPowBits = 0
          · simp only [hqp, ↓reduceIte, List.length_nil]
            unfold chunkMax pinnedSpongeChunkMax; omega
          · simp only [hqp, ↓reduceIte, List.length_cons, List.length_nil]
            unfold chunkMax pinnedSpongeChunkMax; omega
    have hvt_s : verifyWithTensor
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
        sys.fri shape (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof
        (transcriptFromTensor (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) mc.state
          sys.fri shape (claimValues claims) pproof.openingProof) = true := by
      dsimp only [prunedMmcs] at hvt ⊢
      rwa [← hsh]
    unfold verifyWithTensor at hvt_s
    simp only [Bool.and_eq_true, beq_iff_eq] at hvt_s
    have hidxSz := hvt_s.1.1.1.1.2
    have hin := hvt_s.1.1.2
    have hcom_sum : ∀ i, ((P.commitDims i).toList.map (·.width)).sum ≤ rowMax := fun i => by
      simp only [Compiled.Params.commitDims, List.toList_toArray, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      have h2 : 2 ≤ 2 ^ max 1 sys.fri.maxLogArity := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left 1 sys.fri.maxLogArity)
      exact (Nat.mul_le_mul_right _ h2).trans (Nat.le_max_right _ _)
    apply compInDomain_bind_of (compInDomain_deriveSpongeA s₀ _ _ f _ hr_le hnext_le)
    rintro (_ | ⟨sc, t⟩)
    · trivial
    · dsimp only
      apply compInDomain_bind_of (compInDomain_mapHashToSponge ?_)
      · rintro (_ | ⟨inP, comP⟩)
        · trivial
        · exact compInDomain_mapHashToSponge
            (hashCompInRowBound_verifyWithTensor P _ _ _ _ _ _ _ _ _
              (fun b => (hdims_sum b).trans (Nat.le_max_left _ _)) (fun i _ => hcom_sum i))
      · unfold restorePinnedPathsHashM
        dsimp only
        rw [hashCompInRowBound_bind]
        refine ⟨hashCompInRowBound_mapM_oc fun b _ =>
            hashCompInRowBound_restorePathsM (fun r hr => ?_)
              ((hdims_sum b).trans (Nat.le_max_left _ _)),
          ?_⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
          have hk' : k < sys.fri.numQueries := by simpa [P, modelParams] using hk
          have hw := widthsMatch_inputRows_of_inputChecks M sys (hasherOf (spongeToFS s₀ f)) shape
            (claims.map (·.commitment)) pproof _ hidxSz hin b ⟨k, hk'⟩
          simpa [P, modelParams, Array.getElem_ofFn, modelProof, List.getD_eq_getElem?_getD] using hw
        · rw [hashCompInRowBound_bind]
          refine ⟨hashCompInRowBound_mapM_oc fun i _ =>
              hashCompInRowBound_restorePathsM (fun r hr => ?_) (hcom_sum i),
            by split <;> trivial⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
          simp only [Array.getElem_toList, Array.getElem_ofFn, Compiled.Params.commitDims,
            List.toList_toArray, Merkle.widthsMatch, Bool.and_true, beq_iff_eq,
            Compiled.Params.size_encRow_pair]
  · rw [dite_eq_right htwo]
    trivial

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem nextMsgPinned_multi_length_le
    (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : m0.length ≤ pinnedFirstMsgMax sys B)
    (hpm : pm.length ≤ pinnedMsgMax sys B M.extData.d)
    (hmid : mid.length ≤ 1)
    (hacc_sz : pproof.intermediateAccumulators.size ≤ sys.circuits.size)
    (hfp_sz : pproof.openingProof.finalPoly.size = sys.fri.finalPolyLen)
    (hcv_le : ∀ ζ' z0', (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
      ζ' z0' pins)).size ≤ 9 * sys.circuits.size * maxWidthBound sys M.extData.d)
    (hrounds : (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active
      pproof.logDegrees)).length ≤ TwoAdicOps.twoAdicity (F := F))
    (j : ℕ) (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) j) :
    (nextMsgPinned (fslots := fslots) (slots := slots) (width := width) true
      M sys (pproof.withPaths #[] #[]) m0 pm mid pins j t).length ≤
      pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F)) := by
  rcases j with _ | _ | _ | _ | _ | _ | j'
  · exact hm0.trans (by unfold pinnedSpongeChunkMax; omega)
  · exact hpm.trans (by unfold pinnedSpongeChunkMax; omega)
  · simp only [nextMsgPinned, List.length_cons, List.length_nil]
    unfold pinnedSpongeChunkMax; omega
  · simp only [nextMsgPinned, secondMessage, Proof.withPaths, List.length_cons,
      List.length_append, List.length_map, Array.length_toList]
    unfold pinnedSpongeChunkMax; omega
  · simp only [nextMsgPinned, List.length_cons, List.length_nil]
    unfold pinnedSpongeChunkMax; omega
  · simp only [nextMsgPinned, List.length_map, Array.length_toList]
    exact (hcv_le _ _).trans (by unfold pinnedSpongeChunkMax; omega)
  · simp only [nextMsgPinned, pinnedTailMsg, Bool.cond_true, messagesMulti, Proof.withPaths,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hjr : j' + 1 ≤ (scheduleOfShape sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)).length
    · simp only [hjr, ↓reduceIte, List.length_cons]
      by_cases hcp : sys.fri.commitPowBits = 0
      · simp only [hcp, ↓reduceIte, List.length_nil]
        unfold pinnedSpongeChunkMax; omega
      · simp only [hcp, ↓reduceIte, List.length_cons, List.length_nil]
        unfold pinnedSpongeChunkMax; omega
    · simp only [hjr, ↓reduceIte, List.length_append, finalMessageMulti,
        List.length_map, Array.length_toList]
      by_cases hqp : sys.fri.queryPowBits = 0
      · simp only [hqp, ↓reduceIte, List.length_nil]
        unfold pinnedSpongeChunkMax; omega
      · simp only [hqp, ↓reduceIte, List.length_cons, List.length_nil]
        unfold pinnedSpongeChunkMax; omega

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem hashCompInRowBound_restorePinnedPathsMultiHashM
    (M : StarkModel F EF K) (sys : System F D_dig)
    (hcap : 0 < sys.fri.maxLogArity)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (pins : Array (Array EF))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width)
      (5 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2)))
    (g : ∀ x, HashOnlyAnswer K D_dig x)
    (rowMax : ℕ)
    (hdims_sum : ∀ b : Fin (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length,
      ((batchDims sys.fri.logBlowup
        ((starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).getD b.val [])).toList.map
          (·.width)).sum ≤ rowMax)
    (hcom_sum : ∀ (P' : Compiled.MultiParams K),
      P'.arities = scheduleOfShape sys.fri (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees) →
      P'.leafWidth = M.leafWidth →
      ∀ i < P'.rounds, ((P'.commitDims i).toList.map (·.width)).sum ≤ rowMax)
    (hinputW : ∀ (b : Fin (starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).length)
      (k : Fin sys.fri.numQueries),
      Merkle.widthsMatch
        (batchDims sys.fri.logBlowup
          ((starkShapePinned sys M.extData.d pproof.active pproof.logDegrees).getD b.val [])).toList
        (((queryRows (pproof.withPaths #[] #[]).openingProof k.val).getD b.val #[]).map
          (·.map M.base.toModel)).toList = true) :
    HashCompInRowBound rowMax
      (restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t) g := by
  unfold restorePinnedPathsMultiHashM
  dsimp only
  apply hashCompInRowBound_bind_of
  · refine hashCompInRowBound_mapM_oc fun b _ => ?_
    apply hashCompInRowBound_restorePathsM
    · intro r hr
      obtain ⟨k, rfl⟩ := mem_toList_ofFn hr
      have hw := hinputW b ⟨k.val, k.isLt⟩
      simpa [modelParamsMulti, modelProofMulti, List.getD_eq_getElem?_getD] using hw
    · exact hdims_sum b
  · intro inRes
    apply hashCompInRowBound_bind_of
    · refine hashCompInRowBound_mapM_oc fun i hi => ?_
      apply hashCompInRowBound_restorePathsM
      · intro r hr
        obtain ⟨k, rfl⟩ := mem_toList_ofFn hr
        exact widthsMatch_commitRowTensorMulti _ _ _ _ _ _ _ _ _ _ _
      · exact hcom_sum _ rfl rfl i (List.mem_range.mp hi)
    · intro comRes
      split <;> trivial

omit [DecidableEq F] [DecidableEq EF] in
/-- `CompInDomain` discharge for a single accepted multi-arity-FRI shard. -/
private theorem compInDomain_shardCompMulti_of_accepts
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (hcap : 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : m0.length ≤ pinnedFirstMsgMax sys B)
    (hpm : pm.length ≤ pinnedMsgMax sys B M.extData.d)
    (hmid : mid.length ≤ 1)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hcheck : checkAfterChallengesPinned true
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    CompInDomain
      (concreteEncQuery F EF D_dig K
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeRowMax sys M.extData.d M.leafWidth))
      (shardCompPinnedMultiSponge s₀ M sys B pproof m0 pm mid pins) f := by
  set stepMax := pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  set rowMax := pinnedSpongeRowMax sys M.extData.d M.leafWidth
  set shape := starkShapePinned sys M.extData.d pproof.active pproof.logDegrees
  have hact_sz : pproof.active.size = sys.circuits.size := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.2
  have hacc_sz : pproof.intermediateAccumulators.size ≤ sys.circuits.size := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2.symm ▸ (length_activeIndices_le pproof.active).trans hact_sz.le
  obtain ⟨hdims_sum, hcv_sum⟩ := starkShapePinned_bounds sys M.extData.d pproof.active
    pproof.logDegrees hact_sz
  set mc := mainChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) s pproof
  set claims := openingClaimsPinned sys pproof mc.zeta z0 pins
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaimsPinned sys pproof hshape hfixed mc.zeta z0 pins hpins, ← M.degree_eq]
  unfold shardCompPinnedMultiSponge
  rw [dite_eq_left hcap]
  by_cases htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)
  · rw [dite_eq_left htwo]
    dsimp only
    set arities := scheduleOfShape sys.fri shape
    set P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    simp only [checkAfterChallengesPinned, Bool.and_eq_true, ↓reduceIte,
      verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
      verifyFromTensorWithSchedule] at hcheck
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, ⟨hwu, hfs_c, hvt⟩⟩, _⟩ := hcheck
    have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) pproof.openingProof = true := by
      dsimp only [prunedMmcs] at hfs_c
      rwa [hsh] at hfs_c
    have hfs' := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hfs'
    have hschedV : scheduleValid sys.fri shape arities = true := hfs'.1.1.1.1.1.1.1.1.1.1.2
    have ha_le : ∀ a ∈ arities, a ≤ sys.fri.maxLogArity :=
      fun a ha => ((scheduleValid_iff.mp hschedV).1 a ha).2
    have hfp_sz : pproof.openingProof.finalPoly.size = sys.fri.finalPolyLen := hfs'.1.1.2
    have hwu' : widthsUniform claims = true := hwu
    have hcv_le : ∀ ζ' z0', (claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[])
        ζ' z0' pins)).size ≤ 9 * sys.circuits.size * maxWidthBound sys M.extData.d := by
      intro ζ' z0'
      have heq1 : claimValues (openingClaimsPinned sys (pproof.withPaths #[] #[]) ζ' z0' pins) =
          claimValues (openingClaimsPinned sys pproof ζ' z0' pins) := rfl
      rw [heq1, claimValues_openingClaimsPinned_indep sys pproof ζ' z0' mc.zeta z0 pins,
        claimValues_size_eq_of_widthsUniform hwu', hsh]
      exact hcv_sum
    have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
    have hr_le : deriveSpongeQueries (pinnedSpongeDigCap B) (5 + (P.rounds + 2)) ≤ stepMax :=
      deriveSpongeQueries_mono _ (by omega)
    have hvt_s : verifyWithTensorMulti
        (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
        sys.fri shape arities (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        pproof.openingProof
        (transcriptFromTensorMulti (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) mc.state
          sys.fri shape arities (claimValues claims) pproof.openingProof) = true := by
      dsimp only [prunedMmcs] at hvt ⊢
      have haux : ∀ sh, sh = shape →
          verifyWithTensorMulti
            (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
            sys.fri sh (scheduleOfShape sys.fri sh) (claims.map (·.commitment))
            (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensorMulti (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
              mc.state sys.fri sh (scheduleOfShape sys.fri sh) (claimValues claims)
              pproof.openingProof) = true →
          verifyWithTensorMulti
            (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
            (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
            sys.fri shape arities (claims.map (·.commitment))
            (claimPoints claims) (claimValues claims) pproof.openingProof
            (transcriptFromTensorMulti (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
              mc.state sys.fri shape arities (claimValues claims)
              pproof.openingProof) = true := by
        rintro _ rfl h; exact h
      exact haux (claimShape claims) hsh hvt
    unfold verifyWithTensorMulti at hvt_s
    simp only [Bool.and_eq_true, beq_iff_eq] at hvt_s
    have hidxSz := hvt_s.1.1.1.1.2
    have hin := hvt_s.1.1.2
    have hcom_sum : ∀ (P' : Compiled.MultiParams K), P'.arities = arities →
        P'.leafWidth = M.leafWidth →
        ∀ i < P'.rounds, ((P'.commitDims i).toList.map (·.width)).sum ≤ rowMax := by
      intro P' hPa hPlw i hi
      simp only [Compiled.MultiParams.commitDims, List.toList_toArray, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, hPlw]
      have hi' : i < arities.length := by simpa [Compiled.MultiParams.rounds, hPa] using hi
      have hla : P'.logArity i ≤ sys.fri.maxLogArity := by
        have hget : P'.logArity i = arities[i]'hi' := by
          simp only [Compiled.MultiParams.logArity, hPa, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi', Option.getD_some]
        rw [hget]
        exact ha_le _ (List.getElem_mem hi')
      have hpow : 2 ^ P'.logArity i ≤ 2 ^ max 1 sys.fri.maxLogArity :=
        Nat.pow_le_pow_right (by decide) (hla.trans (Nat.le_max_right 1 sys.fri.maxLogArity))
      exact (Nat.mul_le_mul_right _ hpow).trans (Nat.le_max_right _ _)
    apply compInDomain_bind_of
    · exact compInDomain_deriveSpongeA s₀ _ _ f _ hr_le fun j _ t =>
        nextMsgPinned_multi_length_le M sys B pproof m0 pm mid pins hm0 hpm hmid hacc_sz hfp_sz
          hcv_le hP_rounds j t
    · rintro (_ | ⟨sc, t⟩)
      · trivial
      · dsimp only
        apply compInDomain_bind_of
        · exact compInDomain_mapHashToSponge
            (hashCompInRowBound_restorePinnedPathsMultiHashM M sys hcap pproof pins htwo t _ rowMax
              (fun b => (hdims_sum b).trans (Nat.le_max_left _ _)) hcom_sum
              (fun b k => widthsMatch_inputRows_of_inputChecks M sys (hasherOf (spongeToFS s₀ f))
                shape (claims.map (·.commitment)) pproof _ hidxSz hin b k))
        · rintro (_ | ⟨inP, comP⟩)
          · trivial
          · apply compInDomain_mapHashToSponge
            apply hashCompInRowBound_verifyWithTensorMulti
            · exact fun b => (hdims_sum b).trans (Nat.le_max_left _ _)
            · exact hcom_sum _ rfl rfl
  · rw [dite_eq_right htwo]
    trivial

omit [DecidableEq F] [DecidableEq EF] in
/-- **Main `CompInDomain` discharge for a single accepted shard** (both binary and multi-arity). -/
private theorem compInDomain_shardComp_of_accepts
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (m0 pm mid : RawMsg F EF D_dig) (pins : Array (Array EF))
    (hm0 : m0.length ≤ pinnedFirstMsgMax sys B)
    (hpm : pm.length ≤ pinnedMsgMax sys B M.extData.d)
    (hmid : mid.length ≤ 1)
    (hshape : Stark.shapeOk sys pproof = true)
    (hpins : shardPinsOk sys pproof.active pins = true)
    (β γ acc z0 : EF) (s : UStateTensor F EF D_dig)
    (hcheck : checkAfterChallengesPinned multiArity
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc z0 pins = true) :
    CompInDomain
      (concreteEncQuery F EF D_dig K
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeRowMax sys M.extData.d M.leafWidth))
      (shardCompPinnedSponge s₀ M sys B multiArity pproof m0 pm mid pins) f := by
  cases multiArity with
  | false =>
    exact compInDomain_shardCompBin_of_accepts s₀ M sys B hfixed f pproof m0 pm mid pins
      hm0 hpm hmid hshape hpins β γ acc z0 s hcheck
  | true =>
    exact compInDomain_shardCompMulti_of_accepts s₀ M sys B (hcap rfl) hfixed f pproof m0 pm mid
      pins hm0 hpm hmid hshape hpins β γ acc z0 s hcheck

omit [DecidableEq F] [DecidableEq EF] in
/-- **Main `CompInDomain` discharge for `batchComp`**: every covered attempt `a` accepted by
CertiFRI's concrete executable verifier `batchPinnedPrunedSpongeAccepts` automatically issues
every oracle query of `batchComp` inside the explicit finite domain
`BoundedSpongeQuery F EF D_dig K (pinnedSpongeMaxSteps ...) (pinnedSpongeChunkMax ...)
(pinnedSpongeRowMax ...)`. -/
theorem compInDomain_batchComp_of_accepts
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk)
    (f : ∀ q, STAnsSponge F EF D_dig K fslots slots width q)
    (a : PAttemptPruned F EF D_dig)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) :
    CompInDomain
      (concreteEncQuery F EF D_dig K
        (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F)))
        (pinnedSpongeRowMax sys M.extData.d M.leafWidth))
      (batchComp s₀ M sys B multiArity a) f := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D_dig := batchFirstMessage sys pre
  set pm : RawMsg F EF D_dig := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq] at hacc'
  obtain ⟨⟨⟨_, hsz⟩, hpinsOk⟩, ⟨_, hall⟩, _⟩ := hacc'
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D_dig)
      (proof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hhdr_bounds : ∀ h ∈ pre.headers, h.active.size = sys.circuits.size ∧
      h.logDegrees.size ≤ sys.circuits.size := by
    intro hdr hhdr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr hhdr)
    have hi' : i < pre.headers.size := by simpa using hi
    have hi_pf : i < a.batch.proofs.size := hsz ▸ hi'
    have hsh := hshardOk i pre.headers[i] a.batch.proofs[i]
      (Array.getElem?_eq_getElem hi') (Array.getElem?_eq_getElem hi_pf)
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at hsh
    obtain ⟨⟨⟨⟨hshape, hactEq⟩, _⟩, hldEq⟩, _, _⟩ := hsh
    simp only [Stark.shapeOk, Bool.and_eq_true, beq_iff_eq] at hshape
    have hact_sz : a.batch.proofs[i].active.size = sys.circuits.size :=
      hshape.1.1.1.1.1.1.1.1.1.1.2
    have hld_sz : a.batch.proofs[i].logDegrees.size ≤ sys.circuits.size :=
      hshape.1.1.1.1.1.1.1.1.2.symm ▸ (length_activeIndices_le _).trans hact_sz.le
    exact ⟨(congrArg Array.size hactEq).trans hact_sz,
      (congrArg Array.size hldEq).trans_le hld_sz⟩
  have hm0 : m0.length ≤ pinnedFirstMsgMax sys B :=
    length_batchFirstMessage_le sys B pre hcov.covered.shards hcov.covered.claims
      hcov.covered.messages hcov.covered.message_len hhdr_bounds
  have hpm : pm.length ≤ pinnedMsgMax sys B M.extData.d :=
    length_pinnedMessage_le sys B M.extData.d pre a.pinned hcov.covered.shards hpinsOk
      (fun h hh => (hhdr_bounds h hh).1)
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    simp only [pinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpinsOk
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : i < a.pinned.size := by rw [hpinsOk.1]; exact hi
    have hmem : (hdr, a.pinned[i]) ∈ pre.headers.toList.zip a.pinned.toList := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp only [List.length_zip, Array.length_toList, lt_min_iff]; exact ⟨hi, hpi⟩, by
        have hg : pre.headers[i] = hdr := Option.some.inj (by rw [← Array.getElem?_eq_getElem hi, hh])
        simp [hg]⟩
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpi] using hpinsOk.2 _ hmem
  have hgo : ∀ (i : ℕ) (ps : List (Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))),
      (∀ k p, ps[k]? = some p → a.batch.proofs[i + k]? = some p) →
      CompInDomain
        (concreteEncQuery F EF D_dig K
          (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
          (pinnedSpongeChunkMax sys B M.extData.d (TwoAdicOps.twoAdicity (F := F)))
          (pinnedSpongeRowMax sys M.extData.d M.leafWidth))
        (shardsCompPinnedSponge s₀ M sys B multiArity m0 pm a.pinned ps i) f := by
    intro i ps
    induction ps generalizing i with
    | nil => intro _; trivial
    | cons pproof rest ih =>
      intro hps
      simp only [shardsCompPinnedSponge, compInDomain_bind]
      have hp_i : a.batch.proofs[i]? = some pproof := by simpa using hps 0 pproof rfl
      have hi_pf : i < a.batch.proofs.size := (Array.getElem?_eq_some_iff.mp hp_i).1
      have hi_hdr : i < pre.headers.size := hsz.symm ▸ hi_pf
      have hh_i : pre.headers[i]? = some pre.headers[i] := Array.getElem?_eq_getElem hi_hdr
      have hsh := hshardOk i pre.headers[i] pproof hh_i hp_i
      simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at hsh
      obtain ⟨⟨⟨⟨hshape, hactEq⟩, _⟩, _⟩, _, hcheck⟩ := hsh
      have hpinsP : shardPinsOk sys pproof.active (a.pinned.getD i #[]) = true :=
        hactEq ▸ hpinsShard i pre.headers[i] hh_i
      refine ⟨compInDomain_shardComp_of_accepts s₀ M sys B multiArity hcap hfixed f pproof m0 pm
        [observeNat i] (a.pinned.getD i #[]) hm0 hpm (by simp) hshape hpinsP _ _ _ _ _ hcheck,
        ?_, trivial⟩
      exact ih (i + 1) fun k p hk => by
        rw [Nat.add_right_comm]
        exact hps (k + 1) p hk
  unfold batchComp
  exact hgo 0 (a.batch.proofs.toList.take B.shards) fun k p hk => by
    rw [List.getElem?_take] at hk
    split_ifs at hk
    simpa [Array.getElem?_toList] using hk

end CompInDomainDischarge

/-! ## 5. Concrete Unconditional Standard-QRO Lifting (Zero Abstract Bridge, Zero `CompInDomain`) -/

section ConcreteStdQroUncond

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3

/-- Concrete finite query domain `X` sized for a pinned system `(sys, B)` over `Goldilocks` /
`GoldilocksExt3` / 32-byte `Digest` / `Fp3Model`. -/
abbrev PinnedSpongeQuery (sys : System Goldilocks Digest) (B : Bounds) : Type :=
  BoundedSpongeQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    (pinnedSpongeMaxSteps B 32)
    (pinnedSpongeChunkMax sys B 3 32)
    (pinnedSpongeRowMax sys 3 3)

/-- Concrete finite answer space `Y := Digest × UTensorAns Fp3Model fslots slots width`. -/
abbrev PinnedSpongeAns (fslots slots width : ℕ) : Type :=
  ConcreteSpongeAns Digest Fp3Model fslots slots width

/-- Concrete `STAnsSponge` oracle induced by a classical random oracle
`H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width`. -/
noncomputable abbrev pinnedSpongeOracle (sys : System Goldilocks Digest) (B : Bounds)
    {fslots slots width : ℕ}
    (H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) :
    ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
  concreteSpongeOracle Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    (pinnedSpongeMaxSteps B 32) (pinnedSpongeChunkMax sys B 3 32) (pinnedSpongeRowMax sys 3 3) H

/-- Concrete reversible XOR / additive quantum-oracle permutation on `PinnedSpongeAns`. -/
noncomputable abbrev pinnedOpY {fslots slots width : ℕ} :
    PinnedSpongeAns fslots slots width → Equiv.Perm (PinnedSpongeAns fslots slots width) :=
  concreteOpY (K := Fp3Model) (fslots := fslots) (slots := slots) (width := width)

/-- Canonical zero answer in `PinnedSpongeAns`. -/
noncomputable abbrev pinnedY0 {fslots slots width : ℕ} : PinnedSpongeAns fslots slots width :=
  concreteY0 (K := Fp3Model) (fslots := fslots) (slots := slots) (width := width)

/-- Helper: `measProb` is preserved when two predicates are pointwise equivalent. -/
private theorem measProb_congr {S : Type*} [Fintype S] {P Q : S → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ s, P s ↔ Q s) (ψ : QState S) :
    measProb P ψ = measProb Q ψ := by
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s
  · have hQ : Q s := (h s).mp hP
    simp [proj, hP, hQ]
  · have hQ : ¬ Q s := fun hq => hP ((h s).mpr hq)
    simp [proj, hP, hQ]

/-- **Concrete Unconditional Standard-QRO Lifting over `GoldilocksExt3` + 32-Byte `Digest`**:
instantiates `stdQro_verifyBatchPinned_uncond_of_pinPcsStep` with `concreteSpongeBridge`,
`concreteEncQuery`, `pinnedOpY`, and `pinnedY0`, and discharges `CompInDomain` automatically
via `compInDomain_batchComp_of_accepts`!

Zero abstract `SpongeDbBridge`, zero abstract `encQuery`, zero `hAcc`, and zero `CompInDomain`
in the adversary forgery event. -/
theorem stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep
    {fslots slots width : ℕ} {W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (θ : ℝ) (B : Bounds)
    (multiArity : Bool) (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (V : Variant Goldilocks GoldilocksExt3 Digest)
    (Pd : PinPcsState starkModel sys fslots slots width)
    (hP : ∀ msgs chals, sdoomedPinnedL starkModel sys V θ B Pd msgs chals →
      sdoomedPinnedL starkModel sys V θ B (pinPcs multiArity starkModel sys θ) msgs chals)
    (P_att : PAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop)
    (hdecV : ∀ a, BatchCoveredPinned sys B a → P_att a → PreOk sys B a.batch.preamble →
      V.dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (hshardV : ∀ (γ : GoldilocksExt3) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)),
      i < B.shards →
      V.shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP starkModel sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {advU : ℕ →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : B.shards * shardQueriesPinnedSponge sys B 32 ≤ Nv)
    (attempt : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) =>
        batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
          (pinnedSpongeOracle sys B H) (attempt a) = true ∧
        BatchCoveredPinned sys B (attempt a) ∧
        P_att (attempt a) ∧
        ¬ BatchHasWitness starkModel sys (attempt a))] :
    (1 / (Fintype.card (PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a : PinnedSpongeQuery sys B × (PinnedSpongeAns fslots slots width × W_aux) =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * (Nv : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  have hd : starkModel.extData.d = 3 := rfl
  have hlw : starkModel.leafWidth = 3 := rfl
  set stepMax := pinnedSpongeMaxSteps B 32
  set chunkMax := pinnedSpongeChunkMax sys B 3 32
  set rowMax := pinnedSpongeRowMax sys 3 3
  have hmain := stdQro_verifyBatchPinned_uncond_of_pinPcsStep
    (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      stepMax chunkMax rowMax)
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      stepMax chunkMax rowMax)
    (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      stepMax chunkMax rowMax)
    (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      stepMax chunkMax rowMax)
    (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
      stepMax chunkMax rowMax)
    s₀ starkModel sys θ B multiArity hcap V Pd hP P_att hdecV hshardV hplain
    Fp3Model.two_ne_zero hmainW hfixed hheightOk hθ0 hθ1 hgap hL hεpcs hfslots hstep hε h0
    pinnedOpY pinnedY0 concreteOpY_y0 hAdvU hψ0 Q Nv hNv attempt
    (fun a => ¬ BatchHasWitness starkModel sys a)
    (fun l f a => batchViolatesPinnedJ_of_not_batchHasWitness s₀ starkModel sys θ l f a)
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  rw [hcardD] at hmain
  have heq :
      (∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) =
      (∑ H : PinnedSpongeQuery sys B → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          batchPinnedPrunedSpongeAccepts s₀ starkModel sys multiArity
            (pinnedSpongeOracle sys B H) (attempt a) = true ∧
          BatchCoveredPinned sys B (attempt a) ∧
          P_att (attempt a) ∧
          CompInDomain
            (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
            (batchComp s₀ starkModel sys B multiArity (attempt a))
            (pinnedSpongeOracle sys B H) ∧
          ¬ BatchHasWitness starkModel sys (attempt a))
        (runWithOracle H advU (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_congr rfl fun H _ => measProb_congr (fun a => ?_) _
    constructor
    · rintro ⟨hacc, hcov, hPatt, hnw⟩
      have hdom := compInDomain_batchComp_of_accepts s₀ starkModel sys B multiArity hcap hfixed
        (pinnedSpongeOracle sys B H) (attempt a) hacc hcov
      exact ⟨hacc, hcov, hPatt, hdom, hnw⟩
    · rintro ⟨hacc, hcov, hPatt, _, hnw⟩
      exact ⟨hacc, hcov, hPatt, hnw⟩
  rw [heq]
  exact hmain

/-- `|PinnedSpongeAns fslots slots width| ≥ 2 ^ 256` (since `|Digest| = 2 ^ 256` and
`UTensorAns` is nonempty). -/
theorem card_pinnedSpongeAns_ge (fslots slots width : ℕ) :
    (2 : ℝ) ^ 256 ≤ (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [Cryptix.CertiFRI.P3.card_digest]; norm_num
  have hposU : (1 : ℝ) ≤ (Fintype.card (UTensorAns Fp3Model fslots slots width) : ℝ) := by
    have : Nonempty (UTensorAns Fp3Model fslots slots width) :=
      ⟨(fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos width⟩)⟩
    exact_mod_cast Fintype.card_pos (α := UTensorAns Fp3Model fslots slots width)
  rw [Fintype.card_prod, Nat.cast_mul, hcardD]
  nlinarith

set_option maxRecDepth 4000 in
/-- Arithmetic absorption for full-Goldilocks `ε_rbr ≤ (3 / 4) / 2 ^ 128` (`~61.7` bits):
cleanly bounds `24 * (Q + Nv)^2 / 2^128 + 96 * (Q + Nv)^3 / 2^256 + 2 * Nv / |Y|` by
`(7 / 8) * ((Q + Nv)^2 / 2^123)` whenever `(Q + Nv)^2 ≤ 2^123` (which holds in particular for
all `Q + Nv ≤ 2^61`). -/
theorem fullCap_qrom_bound_61_5 {Q Nv : ℕ} {cardY : ℝ}
    (hQ : (Q + Nv) ^ 2 ≤ 2 ^ 123)
    (hY : (2 : ℝ) ^ 256 ≤ cardY) :
    24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
      96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
      2 * (Nv : ℝ) / cardY ≤
      (7 / 8 : ℝ) * (((Q + Nv : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  set N : ℝ := (Q + Nv : ℝ)
  have hN_cast : ((Q + Nv : ℕ) : ℝ) = N := Nat.cast_add Q Nv
  have hN_nn : 0 ≤ N := by positivity
  have hN_sq_le : N ^ 2 ≤ (2 : ℝ) ^ 123 := by
    rw [← hN_cast]; exact_mod_cast hQ
  have hN_le : N ≤ (2 : ℝ) ^ 62 := by
    nlinarith
  have hterm1 : 24 * ((Q + Nv : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 =
      (3 / 4 : ℝ) * (N ^ 2 / (2 : ℝ) ^ 123) := by
    rw [hN_cast]; ring
  have hterm2 : 96 * ((Q + Nv : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 ≤
      (1 / 16 : ℝ) * (N ^ 2 / (2 : ℝ) ^ 123) := by
    rw [hN_cast]
    have hN3 : N ^ 3 ≤ (2 : ℝ) ^ 62 * N ^ 2 := by
      calc N ^ 3 = N * N ^ 2 := by ring
        _ ≤ (2 : ℝ) ^ 62 * N ^ 2 := mul_le_mul_of_nonneg_right hN_le (sq_nonneg N)
    calc 96 * N ^ 3 / (2 : ℝ) ^ 256
        ≤ 96 * ((2 : ℝ) ^ 62 * N ^ 2) / (2 : ℝ) ^ 256 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 (by norm_num)) (by positivity)
      _ = (96 / (2 : ℝ) ^ 71) * (N ^ 2 / (2 : ℝ) ^ 123) := by ring
      _ ≤ (1 / 16 : ℝ) * (N ^ 2 / (2 : ℝ) ^ 123) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hterm3 : 2 * (Nv : ℝ) / cardY ≤ (1 / 16 : ℝ) * (N ^ 2 / (2 : ℝ) ^ 123) := by
    rcases Nat.eq_zero_or_pos Nv with rfl | hNv_pos
    · simp only [Nat.cast_zero, mul_zero, zero_div]
      positivity
    · have h1_le_Nv : (1 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hNv_pos
      have hNv_le_N : (Nv : ℝ) ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) Q]
      have hNv_le_sq : (Nv : ℝ) ≤ N ^ 2 := by nlinarith
      calc 2 * (Nv : ℝ) / cardY
          ≤ 2 * (Nv : ℝ) / (2 : ℝ) ^ 256 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hY
        _ ≤ 2 * N ^ 2 / (2 : ℝ) ^ 256 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNv_le_sq (by norm_num))
              (by positivity)
        _ = (2 / (2 : ℝ) ^ 133) * (N ^ 2 / (2 : ℝ) ^ 123) := by ring
        _ ≤ (1 / 16 : ℝ) * (N ^ 2 / (2 : ℝ) ^ 123) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

end ConcreteStdQroUncond

end Cryptix.CertiFRI.Qrom
