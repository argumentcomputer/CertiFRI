import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeys

/-!
# Freshness from good answers, and the bad event of the salts and the stream

A computation is `FQP G c l Post` when each of its queries is fresh as long as every earlier fresh
answer `y` was good at the log `l'` before it (`G l' y`), and its outcomes on good answers
satisfy `Post`. With `G = GoodW W` (an answer is good when it differs from every earlier answer
and lies outside a fixed set `W` of digests), a programmed run whose stream has pairwise distinct
entries outside `W` is fresh (`progFresh_of_FQP`). This conclusion does not depend on how the
computation was chosen, so it holds for a computation that depends on the stream.

The bad event `BadSO W σ ω` (two salts of distinct coordinates equal, two stream entries equal, or
a stream entry in `W`) has average probability at most
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · |W| / |Digest|` (`avg_ind_badSO_le`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle

/-! ## Freshness from good answers -/

section FQP

/-- Every query is fresh while every earlier fresh answer was good, and every outcome on good
answers satisfies `Post`. -/
def FQP (G : Log ByteAns → Digest → Prop) {α : Type} :
    OracleComp ByteAns α → Log ByteAns → (α → Log ByteAns → Prop) → Prop
  | .pure a, l, P => P a l
  | .queryBind x k, l, P => l.dlookup x = none ∧ ∀ y, G l y → FQP G (k y) (l ++ [⟨x, y⟩]) P

variable {G : Log ByteAns → Digest → Prop}

theorem FQP.pure {α : Type} {a : α} {l : Log ByteAns} {P : α → Log ByteAns → Prop}
    (h : P a l) : FQP G (OracleComp.pure a) l P := h

theorem FQP.bind {α β : Type} {c : OracleComp ByteAns α} {g : α → OracleComp ByteAns β}
    {l : Log ByteAns} {P : α → Log ByteAns → Prop} {R : β → Log ByteAns → Prop}
    (hc : FQP G c l P) (hg : ∀ a l', P a l' → FQP G (g a) l' R) : FQP G (c.bind g) l R := by
  induction c generalizing l with
  | pure a => exact hg a l hc
  | queryBind x k ih => exact ⟨hc.1, fun y hy => ih y (hc.2 y hy)⟩

theorem FQP.mono {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {P P' : α → Log ByteAns → Prop} (h : FQP G c l P) (hP : ∀ a l', P a l' → P' a l') :
    FQP G c l P' := by
  induction c generalizing l with
  | pure a => exact hP a l h
  | queryBind x k ih => exact ⟨h.1, fun y hy => ih y (h.2 y hy)⟩

/-- The log of an outcome extends the starting log. -/
theorem FQP.prefix {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {P : α → Log ByteAns → Prop} (h : FQP G c l P) :
    FQP G c l fun a l' => l <+: l' ∧ P a l' := by
  induction c generalizing l with
  | pure a => exact ⟨List.prefix_refl l, h⟩
  | queryBind x k ih =>
    exact ⟨h.1, fun y hy => (ih y (h.2 y hy)).mono fun _ _ h' =>
      ⟨(List.prefix_append _ _).trans h'.1, h'.2⟩⟩

/-- An answer is good when it differs from every answer of the log and lies outside `W`. -/
def GoodW (W : Finset Digest) (l : Log ByteAns) (y : Digest) : Prop :=
  (∀ e ∈ l, (e.2 : Digest) ≠ y) ∧ y ∉ W

/-- The answers of a log. -/
def answers (l : Log ByteAns) : List Digest := l.map fun e => (e.2 : Digest)

/-- **A programmed run from good answers is fresh**: if its stream holds enough pairwise distinct
entries outside `W`, distinct from the answers of the starting log. -/
theorem progFresh_of_FQP (W : Finset Digest) {α : Type} :
    ∀ (c : OracleComp ByteAns α) (N : ℕ) (l : Log ByteAns) (ω : List Digest)
      {P : α → Log ByteAns → Prop}, c.QueryBound N → N ≤ ω.length → FQP (GoodW W) c l P →
      (answers l ++ ω).Nodup → (∀ y ∈ ω, y ∉ W) → ProgFresh c l ω
  | .pure _, _, _, _, _, _, _, _, _, _ => trivial
  | .queryBind x k, N, l, ω, P, hq, hN, hf, hnd, hW => by
    cases N with
    | zero => exact absurd hq (queryBound_queryBind_zero (Y := ByteAns) x k)
    | succ N =>
      cases ω with
      | nil => simp at hN
      | cons y ω =>
        have hnd' : (answers (l ++ [⟨x, y⟩]) ++ ω).Nodup := by
          simpa [answers, List.map_append, List.append_assoc] using hnd
        have hy : ∀ e ∈ l, (e.2 : Digest) ≠ y := by
          intro e he hey
          have h2 : (answers l ++ [y]).Nodup := by
            have := hnd'.sublist (List.sublist_append_left _ ω)
            simpa [answers] using this
          exact List.disjoint_of_nodup_append h2
            (List.mem_map.mpr ⟨e, he, hey⟩) (List.mem_singleton_self y)
        refine ⟨hf.1, ?_⟩
        exact progFresh_of_FQP W (k y) N _ ω (hq y) (by simp at hN; omega)
          (hf.2 y ⟨hy, hW y List.mem_cons_self⟩) hnd' fun z hz => hW z (List.mem_cons_of_mem _ hz)

/-- From the empty log: a stream of `B ≥ N` pairwise distinct digests outside `W`. -/
theorem progFresh_ofFn_of_FQP (W : Finset Digest) {α : Type} {c : OracleComp ByteAns α}
    {N B : ℕ} {P : α → Log ByteAns → Prop} (hq : c.QueryBound N) (hNB : N ≤ B)
    (hf : FQP (GoodW W) c [] P) {ω : Fin B → Digest} (hinj : Function.Injective ω)
    (hW : ∀ i, ω i ∉ W) : ProgFresh c [] (List.ofFn ω) :=
  progFresh_of_FQP W c N [] _ hq (by simpa using hNB) hf
    (by simpa [answers] using List.nodup_ofFn.mpr hinj)
    fun y hy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact hW i

end FQP

/-! ## Collisions of uniform families -/

section Collision

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

/-- Two distinct coordinates of a uniform family are equal with probability `1 / |A|`. -/
theorem avg_ind_eq_coord_le {i j : ι} (hij : i ≠ j) :
    avg (fun ρ : ι → A => DecodeZk.ind (ρ i = ρ j)) ≤ 1 / Fintype.card A := by
  rw [← avg_equiv (Equiv.piSplitAt i fun _ => A).symm]
  rw [avg_prod]
  have e : ∀ (a : A) (b : ∀ k : {k // k ≠ i}, A),
      DecodeZk.ind ((Equiv.piSplitAt i fun _ => A).symm (a, b) i =
        (Equiv.piSplitAt i fun _ => A).symm (a, b) j) = DecodeZk.ind (a = b ⟨j, hij.symm⟩) := by
    intro a b
    simp [Equiv.piSplitAt_symm_apply, hij.symm]
  simp only [e]
  refine (avg_mono fun a => ?_).trans (le_of_eq (avg_const _))
  rw [avg_pi_eval (F := fun _ : {k // k ≠ i} => A) ⟨j, hij.symm⟩ fun d => DecodeZk.ind (a = d)]
  exact avg_ind_le_of_unique _ fun b c hb hc => hb.symm.trans hc

/-- **Birthday bound**: some two distinct coordinates of `xs` are equal with probability at most
`|xs|² / |A|`. -/
theorem avg_ind_collision_le (xs : List ι) :
    avg (fun ρ : ι → A => DecodeZk.ind (∃ i ∈ xs, ∃ j ∈ xs, i ≠ j ∧ ρ i = ρ j)) ≤
      ((xs.length * xs.length : ℕ) : ℝ) * (1 / Fintype.card A) := by
  classical
  have key := avg_ind_exists_le (xs ×ˢ xs)
    (fun (p : ι × ι) (ρ : ι → A) => p.1 ≠ p.2 ∧ ρ p.1 = ρ p.2)
    (δ := 1 / (Fintype.card A : ℝ)) fun p _ => by
      rw [← avg_indicator, avg_ite_eq_avg_ind]
      by_cases hp : p.1 = p.2
      · refine le_of_eq_of_le (b := avg fun _ : ι → A => (0 : ℝ)) (congrArg avg (funext
          fun ρ => DecodeZk.ind_of_not fun h => h.1 hp)) ?_
        rw [avg_const]
        positivity
      · refine le_of_eq_of_le (congrArg avg (funext fun ρ => ?_)) (avg_ind_eq_coord_le hp)
        exact congrArg DecodeZk.ind (propext ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩)
  have hfun : ∀ ρ : ι → A, DecodeZk.ind (∃ i ∈ xs, ∃ j ∈ xs, i ≠ j ∧ ρ i = ρ j) =
      if ∃ p ∈ xs ×ˢ xs, p.1 ≠ p.2 ∧ ρ p.1 = ρ p.2 then (1 : ℝ) else 0 := fun ρ => by
    have hiff : (∃ i ∈ xs, ∃ j ∈ xs, i ≠ j ∧ ρ i = ρ j) ↔
        ∃ p ∈ xs ×ˢ xs, p.1 ≠ p.2 ∧ ρ p.1 = ρ p.2 :=
      ⟨fun ⟨i, hi, j, hj, h⟩ => ⟨(i, j), List.mem_product.mpr ⟨hi, hj⟩, h⟩,
        fun ⟨p, hp, h⟩ => ⟨p.1, (List.mem_product.mp hp).1, p.2, (List.mem_product.mp hp).2, h⟩⟩
    rw [ind_eq_ite]
    exact if_congr hiff rfl rfl
  rw [show (fun ρ : ι → A => DecodeZk.ind (∃ i ∈ xs, ∃ j ∈ xs, i ≠ j ∧ ρ i = ρ j)) =
    _ from funext hfun]
  refine key.trans (le_of_eq ?_)
  rw [List.length_product]

end Collision

/-! ## The bad event of the salts and the stream -/

section Bad

variable {nF H L B : ℕ}

/-- The salt table read as one family over its coordinates. -/
def flatSalt (σ : SaltRnd nF H L) : Fin (nF + 3) × Fin H × Fin L → Wire.Salt :=
  fun c => σ c.1 c.2.1 c.2.2

/-- `flatSalt` as an equivalence. -/
def flatSaltEquiv : SaltRnd nF H L ≃ (Fin (nF + 3) × Fin H × Fin L → Wire.Salt) where
  toFun := flatSalt
  invFun f t h j := f (t, h, j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The bad event**: two salts of distinct coordinates are equal, two stream entries are
equal, or a stream entry lies in `W`. -/
def BadSO (W : Finset Digest) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Prop :=
  ¬ Function.Injective (flatSalt σ) ∨ ¬ Function.Injective ω ∨ ∃ i, ω i ∈ W

theorem not_injective_iff {α β : Type} [Fintype α] (f : α → β) :
    ¬ Function.Injective f ↔ ∃ i ∈ (Finset.univ : Finset α).toList,
      ∃ j ∈ (Finset.univ : Finset α).toList, i ≠ j ∧ f i = f j := by
  constructor
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, hij, hne⟩ := h
    exact ⟨i, by simp, j, by simp, hne, hij⟩
  · rintro ⟨i, -, j, -, hne, hij⟩ hinj
    exact hne (hinj hij)

/-- **The bad event has probability at most**
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · |W| / |Digest|`. -/
theorem avg_ind_badSO_le (W : Finset Digest) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (BadSO W σω.1 σω.2)) ≤
      (((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * ((W.card : ℝ) / Fintype.card Digest) := by
  classical
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest), DecodeZk.ind (BadSO W σω.1 σω.2) ≤
      DecodeZk.ind (¬ Function.Injective (flatSalt σω.1)) +
        (DecodeZk.ind (¬ Function.Injective σω.2) + DecodeZk.ind (∃ i, σω.2 i ∈ W)) :=
    fun σω => (DecodeZk.ind_or_le _ _).trans (add_le_add le_rfl (DecodeZk.ind_or_le _ _))
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_add, avg_prod, avg_prod, avg_prod]
  have hs : avg (fun σ : SaltRnd nF H L => avg (fun _ : Fin B → Digest =>
      DecodeZk.ind (¬ Function.Injective (flatSalt σ)))) ≤
      (((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) := by
    simp only [avg_const]
    have e := avg_equiv (flatSaltEquiv (nF := nF) (H := H) (L := L))
      (fun f => DecodeZk.ind (¬ Function.Injective f))
    refine le_of_eq_of_le e ?_
    refine le_of_eq_of_le (congrArg avg (funext fun f => congrArg DecodeZk.ind
      (propext (not_injective_iff f)))) ?_
    have hc := avg_ind_collision_le (A := Wire.Salt)
      (Finset.univ : Finset (Fin (nF + 3) × Fin H × Fin L)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc.trans_eq (by push_cast; ring)
  have hw : avg (fun _ : SaltRnd nF H L => avg (fun ω : Fin B → Digest =>
      DecodeZk.ind (¬ Function.Injective ω))) ≤ ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) := by
    rw [avg_const]
    refine le_of_eq_of_le (congrArg avg (funext fun f => congrArg DecodeZk.ind
      (propext (not_injective_iff f)))) ?_
    have hc := avg_ind_collision_le (A := Digest) (Finset.univ : Finset (Fin B)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hm : avg (fun _ : SaltRnd nF H L => avg (fun ω : Fin B → Digest =>
      DecodeZk.ind (∃ i, ω i ∈ W))) ≤ B * ((W.card : ℝ) / Fintype.card Digest) := by
    rw [avg_const]
    exact avg_ind_exists_mem_le W B
  linarith

end Bad

end Cryptix.CertiFRI.Zk.WholeProof
