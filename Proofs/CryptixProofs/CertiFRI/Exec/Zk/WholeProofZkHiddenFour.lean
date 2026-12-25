import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoResidAgree

/-!
# Four aligned logs of runs that differ in their leaves

Leaf keys `leaf e s` are fixed by a row code `e` and a salt `s`, and the pair is fixed by the key
(`hinj`). Two runs over trees with row codes `e₁`, `e₂` per coordinate and salt tables `s₁`, `s₂`
query, position by position, equal keys or the leaves of one coordinate `k` of the two trees
(`GenRel`).

Take the real and the layout trees `er`, `el` and two tables `σ`, `σ'` equal wherever the real
and the layout rows are equal. Compare the real and the layout run on `σ` (`a`, `b`) and on `σ'`
(`a'`, `b'`) through the four pairs real-real, layout-layout and the two crossed pairs. A real key
equal to the layout key on one table is then equal to both on the other table: if `a = b` and
the crossed pair puts `a`, `b'` at a coordinate `k`, the layout pair puts `b`, `b'` at some `k₂`;
`b'` fixes `el k = el k₂`, and `a = b` gives `er k = el k₂`, so the rows of `k` are equal, the two
tables agree at `k`, and `a = b'` (`GenRel.cross`). Hence the shared entries of the real and the
layout log are the same on both tables (`agreeLog_four`), and on one table every key of either
log outside the shared entries is the leaf of a coordinate where the rows differ
(`hidden_left`, `hidden_right`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle

/-! ## Shared entries -/

section Agree

theorem agreeLog_cons (p r : Sigma ByteAns) (l m : Log ByteAns) :
    agreeLog (p :: l) (r :: m) = if p = r then p :: agreeLog l m else agreeLog l m := by
  unfold agreeLog
  rw [List.zip_cons_cons, List.filterMap_cons]
  split_ifs <;> rfl

theorem agreeLog_nil_left (m : Log ByteAns) : agreeLog [] m = [] := by
  simp [agreeLog]

theorem agreeLog_nil_right (l : Log ByteAns) : agreeLog l [] = [] := by
  simp [agreeLog]

theorem agreeLog_comm : ∀ l m : Log ByteAns, agreeLog l m = agreeLog m l
  | [], m => by rw [agreeLog_nil_left, agreeLog_nil_right]
  | _ :: _, [] => by rw [agreeLog_nil_left, agreeLog_nil_right]
  | p :: l, r :: m => by
    rw [agreeLog_cons, agreeLog_cons, agreeLog_comm l m]
    by_cases h : p = r
    · subst h
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]

theorem sigma_eq_iff_fst {p r : Sigma ByteAns} (h2 : p.2 = r.2) : p = r ↔ p.1 = r.1 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := r
  dsimp only at h2 ⊢
  subst h2
  exact ⟨fun h => congrArg Sigma.fst h, fun h => by subst h; rfl⟩

end Agree

/-! ## Leaves at a common coordinate -/

section Four

variable {E κ S : Type} (leaf : E → S → DomainSep.KeyedInput)

/-- Equal keys, or the leaves at a common coordinate `k` of two trees, with row codes `e₁ k`,
`e₂ k` and salts `s₁ k`, `s₂ k`. -/
def GenRel (e₁ e₂ : κ → E) (s₁ s₂ : κ → S) (x x' : DomainSep.KeyedInput) : Prop :=
  x = x' ∨ ∃ k, x = leaf (e₁ k) (s₁ k) ∧ x' = leaf (e₂ k) (s₂ k)

/-- `GenRel` on the keys of two log entries with equal answers. -/
def GenE (e₁ e₂ : κ → E) (s₁ s₂ : κ → S) (p q : Sigma ByteAns) : Prop :=
  GenRel leaf e₁ e₂ s₁ s₂ p.1 q.1 ∧ p.2 = q.2

variable {leaf}

theorem GenRel.symm {e₁ e₂ : κ → E} {s₁ s₂ : κ → S} {x x' : DomainSep.KeyedInput}
    (h : GenRel leaf e₁ e₂ s₁ s₂ x x') : GenRel leaf e₂ e₁ s₂ s₁ x' x :=
  h.imp Eq.symm fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩

theorem GenE.symm {e₁ e₂ : κ → E} {s₁ s₂ : κ → S} {p q : Sigma ByteAns}
    (h : GenE leaf e₁ e₂ s₁ s₂ p q) : GenE leaf e₂ e₁ s₂ s₁ q p :=
  ⟨h.1.symm, h.2.symm⟩

variable (hinj : ∀ e s e' s', leaf e s = leaf e' s' → e = e' ∧ s = s')
include hinj

/-- **A key shared on one table is shared on the other**: `u = v`, `u` and `w` related across the
trees `e₁`, `e₂` and the tables `σ`, `σ'`, `v` and `w` related within the tree `e₂`; the tables
agree where the rows agree. -/
theorem GenRel.cross {e₁ e₂ : κ → E} {σ σ' : κ → S} (hK : ∀ k, e₁ k = e₂ k → σ k = σ' k)
    {u v w : DomainSep.KeyedInput} (huv : u = v) (hx : GenRel leaf e₁ e₂ σ σ' u w)
    (hl : GenRel leaf e₂ e₂ σ σ' v w) : u = w := by
  rcases hx with h | ⟨k, hu, hw⟩
  · exact h
  rcases hl with h | ⟨k₂, hv, hw₂⟩
  · exact huv.trans h
  obtain ⟨he, -⟩ := hinj _ _ _ _ (hw.symm.trans hw₂)
  obtain ⟨he', -⟩ := hinj _ _ _ _ ((hu.symm.trans huv).trans hv)
  have hk : e₁ k = e₂ k := he'.trans he.symm
  rw [hu, hw, hk, hK k hk]

/-- **The four keys at one position**: the real and the layout key are equal on `σ` exactly when
they are on `σ'`, and then the real key is the same on both tables. -/
theorem genRel_four {er el : κ → E} {σ σ' : κ → S} (hK : ∀ k, er k = el k → σ k = σ' k)
    {a b a' b' : DomainSep.KeyedInput} (hX : GenRel leaf er el σ σ' a b')
    (hX' : GenRel leaf er el σ' σ a' b) (hS : GenRel leaf er er σ σ' a a')
    (hL : GenRel leaf el el σ σ' b b') : (a = b ↔ a' = b') ∧ (a = b → a = a') := by
  have f1 : a = b → a = b' := fun h => GenRel.cross hinj hK h hX hL
  have f2 : a = b → b = a' := fun h =>
    GenRel.cross hinj (fun k h' => hK k h'.symm) h.symm hX'.symm hS
  have f3 : a' = b' → a' = b := fun h =>
    GenRel.cross hinj (fun k h' => (hK k h').symm) h hX' hL.symm
  have f4 : a' = b' → b' = a := fun h =>
    GenRel.cross hinj (fun k h' => (hK k h'.symm).symm) h.symm hX.symm hS.symm
  exact ⟨⟨fun h => (f2 h).symm.trans (h.symm.trans (f1 h)),
    fun h => (f4 h).symm.trans (h.symm.trans (f3 h))⟩, fun h => h.trans (f2 h)⟩

/-- **The shared entries of the real and the layout log are the same on both tables.** -/
theorem agreeLog_four {er el : κ → E} {σ σ' : κ → S} (hK : ∀ k, er k = el k → σ k = σ' k) :
    ∀ {la lb la' lb' : Log ByteAns}, List.Forall₂ (GenE leaf er er σ σ') la la' →
      List.Forall₂ (GenE leaf er el σ σ') la lb' → List.Forall₂ (GenE leaf er el σ' σ) la' lb →
      List.Forall₂ (GenE leaf el el σ σ') lb lb' → agreeLog la lb = agreeLog la' lb'
  | _, _, _, _, .nil, _, .nil, _ => by rw [agreeLog_nil_left, agreeLog_nil_left]
  | _, _, _, _, .cons hS hSs, .cons hX hXs, .cons hX' hX's, .cons hL hLs => by
    rename_i p q l l' r' lb'₀ r lb₀
    rw [agreeLog_cons, agreeLog_cons, agreeLog_four hK hSs hXs hX's hLs]
    have e₁ : p.2 = r.2 := hS.2.trans hX'.2
    have e₂ : q.2 = r'.2 := hS.2.symm.trans hX.2
    obtain ⟨hiff, heq⟩ := genRel_four hinj hK hX.1 hX'.1 hS.1 hL.1
    by_cases h : p = r
    · have h1 := (sigma_eq_iff_fst e₁).1 h
      have h' : q = r' := (sigma_eq_iff_fst e₂).2 (hiff.1 h1)
      have hpq : p = q := (sigma_eq_iff_fst hS.2).2 (heq h1)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), hpq]
    · have h' : ¬ q = r' := fun h' =>
        h ((sigma_eq_iff_fst e₁).2 (hiff.2 ((sigma_eq_iff_fst e₂).1 h')))
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

omit hinj in
/-- **The unshared keys of the real log** on one table are leaves of coordinates where the real
and the layout rows differ, with the salt of the table. -/
theorem hidden_left {er el : κ → E} {σ : κ → S} :
    ∀ {la lb : Log ByteAns}, List.Forall₂ (GenE leaf er el σ σ) la lb →
      ∀ {x : DomainSep.KeyedInput}, x ∈ la.keys → x ∉ (agreeLog la lb).keys →
        ∃ k, er k ≠ el k ∧ x = leaf (er k) (σ k)
  | _, _, .nil, _, hx, _ => absurd hx (by simp)
  | _, _, .cons hA hAs, x, hx, hn => by
    rename_i p r l m
    rw [agreeLog_cons] at hn
    rw [List.keys_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hpr : ¬ p = r := fun h => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), List.keys_cons] at hn
        exact hn (List.mem_cons_self ..)
      have hne : p.1 ≠ r.1 := fun h => hpr ((sigma_eq_iff_fst hA.2).2 h)
      rcases hA.1 with h | ⟨k, h1, h2⟩
      · exact absurd h hne
      · refine ⟨k, fun he => hne ?_, h1⟩
        rw [h1, h2, he]
    · refine hidden_left hAs hx fun hm => hn ?_
      split_ifs
      · rw [List.keys_cons]
        exact List.mem_cons_of_mem _ hm
      · exact hm

omit hinj in
/-- **The unshared keys of the layout log** on one table are leaves of coordinates where the real
and the layout rows differ, with the salt of the table. -/
theorem hidden_right {er el : κ → E} {σ : κ → S} {la lb : Log ByteAns}
    (hA : List.Forall₂ (GenE leaf er el σ σ) la lb) {x : DomainSep.KeyedInput}
    (hx : x ∈ lb.keys) (hn : x ∉ (agreeLog la lb).keys) :
    ∃ k, er k ≠ el k ∧ x = leaf (el k) (σ k) := by
  rw [agreeLog_comm] at hn
  obtain ⟨k, hk, h⟩ := hidden_left (hA.flip.imp fun _ _ h => GenE.symm h) hx hn
  exact ⟨k, Ne.symm hk, h⟩

end Four

end Cryptix.CertiFRI.Zk.WholeProof
