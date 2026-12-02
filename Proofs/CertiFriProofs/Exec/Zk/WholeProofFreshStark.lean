import CertiFriProofs.Exec.Zk.WholeProofFreshBound

/-!
# Tools for the freshness of the STARK and FRI parts

* `mixRnd P a b`, `avg_mixRnd`: the uniform salt table split by a predicate `P` on coordinates;
  mixing two independent uniform tables gives a uniform table.
* `avg_expect_mixRnd_le`: **independent salts in the salt table.** If `c` reads the salt table
  only off the coordinates `P`, and `g` only at them, the average of the expectation of `g` after
  `c` is bounded by a bound on the average of `g` at every outcome of `c`. This is
  `avg_expect_mix_le` for `SaltRnd`: a salted commitment reading only its own tape after phases
  that read other tapes.
* `avg_saltRnd_eval`: a function of one coordinate of the uniform salt table has the uniform
  average over salts.
* `nfP_query_le`: a single query repeats a key only if its key is in the log;
  `avg_nfP_saltedQuery_le`: a salted query whose salt is one coordinate of the uniform table
  repeats a key with probability at most `|l| / card Salt` when the key is injective in the
  salt.
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Oracle.Program
open CertiFri.P3.ByteOracle

/-! ## Mixing the salt table -/

section Mix

variable {nF H L : ℕ}

/-- The salt table taking `a` at the coordinates of `P` and `b` elsewhere. -/
def mixRnd (P : Fin (nF + 3) → Fin H → Fin L → Bool) (a b : SaltRnd nF H L) : SaltRnd nF H L :=
  fun k h j => if P k h j then a k h j else b k h j

theorem mixRnd_mixRnd (P : Fin (nF + 3) → Fin H → Fin L → Bool) (a b : SaltRnd nF H L) :
    mixRnd P (mixRnd P a b) (mixRnd P b a) = a := by
  funext k h j
  unfold mixRnd
  cases P k h j <;> rfl

/-- Mixing two independent uniform salt tables gives a uniform salt table:
`(a, b) ↦ (mix a b, mix b a)` is an involution. -/
theorem avg_mixRnd (P : Fin (nF + 3) → Fin H → Fin L → Bool) (F : SaltRnd nF H L → ℝ) :
    avg (fun a : SaltRnd nF H L => avg (fun b : SaltRnd nF H L => F (mixRnd P a b))) =
      avg F := by
  let f : SaltRnd nF H L × SaltRnd nF H L → SaltRnd nF H L × SaltRnd nF H L :=
    fun p => (mixRnd P p.1 p.2, mixRnd P p.2 p.1)
  have hinv : ∀ p, f (f p) = p := fun p =>
    Prod.ext (mixRnd_mixRnd P p.1 p.2) (mixRnd_mixRnd P p.2 p.1)
  let e : SaltRnd nF H L × SaltRnd nF H L ≃ SaltRnd nF H L × SaltRnd nF H L := ⟨f, f, hinv, hinv⟩
  have h1 := avg_prod (fun p : SaltRnd nF H L × SaltRnd nF H L => F (mixRnd P p.1 p.2))
  have h2 := avg_equiv e (fun q : SaltRnd nF H L × SaltRnd nF H L => F q.1)
  have h3 := avg_prod (fun q : SaltRnd nF H L × SaltRnd nF H L => F q.1)
  have h4 : avg (fun a : SaltRnd nF H L => avg (fun _ : SaltRnd nF H L => F a)) = avg F :=
    congrArg avg (funext fun a => avg_const (F a))
  exact h1.symm.trans (h2.trans (h3.trans h4))

/-- **Independent salts in the salt table.** -/
theorem avg_expect_mixRnd_le {A : Type} (P : Fin (nF + 3) → Fin H → Fin L → Bool)
    (c : SaltRnd nF H L → OracleComp ByteAns A)
    (g : SaltRnd nF H L → A → Log ByteAns → ℝ) (l : Log ByteAns) {β : ℝ}
    (hc : ∀ σ σ', (∀ k h j, P k h j = false → σ k h j = σ' k h j) → c σ = c σ')
    (hg : ∀ σ σ', (∀ k h j, P k h j = true → σ k h j = σ' k h j) → g σ = g σ')
    (hb : ∀ σ0 a l1, Outcome (c σ0) l a l1 → avg (fun σ => g σ a l1) ≤ β) :
    avg (fun σ => expect (g σ) (c σ) l) ≤ β := by
  rw [← avg_mixRnd (fun k h j => !P k h j) (fun σ => expect (g σ) (c σ) l)]
  have e : ∀ sO sU : SaltRnd nF H L,
      expect (g (mixRnd (fun k h j => !P k h j) sO sU))
        (c (mixRnd (fun k h j => !P k h j) sO sU)) l = expect (g sU) (c sO) l := by
    intro sO sU
    rw [hc (mixRnd (fun k h j => !P k h j) sO sU) sO fun k h j hk => by simp [mixRnd, hk],
      hg (mixRnd (fun k h j => !P k h j) sO sU) sU fun k h j hk => by simp [mixRnd, hk]]
  simp only [e]
  refine avg_le_of_le fun sO => ?_
  rw [← expect_avg]
  exact expect_le_of_outcome fun a l1 h => hb sO a l1 h

/-- A function of one coordinate of the uniform salt table has the uniform average. -/
theorem avg_saltRnd_eval (k : Fin (nF + 3)) (h : Fin H) (j : Fin L) (f : Wire.Salt → ℝ) :
    avg (fun σ : SaltRnd nF H L => f (σ k h j)) = avg f := by
  have e1 := avg_pi_eval (F := fun _ : Fin (nF + 3) => Fin H → Fin L → Wire.Salt) k
    (fun τ : Fin H → Fin L → Wire.Salt => f (τ h j))
  have e2 := avg_pi_eval (F := fun _ : Fin H => Fin L → Wire.Salt) h
    (fun τ : Fin L → Wire.Salt => f (τ j))
  have e3 := avg_pi_eval (F := fun _ : Fin L => Wire.Salt) j f
  exact e1.trans (e2.trans e3)

end Mix

/-! ## Single queries -/

section Query

/-- **A single query repeats a key only if its key is in the log.** -/
theorem nfP_query_le (x : DomainSep.KeyedInput) (l : Log ByteAns) :
    nfP (OracleComp.query x : OracleComp ByteAns Digest) l ≤ indR (x ∈ l.keys) := by
  by_cases hx : x ∈ l.keys
  · rw [indR_of hx]
    exact prob_le_one _ _ _
  · rw [indR_of_not hx]
    refine le_of_eq (prob_eq_zero_of_outcome ?_)
    intro r l' h hE
    have hn : l.dlookup x = none := List.dlookup_eq_none.mpr hx
    have h' : Outcome (OracleComp.queryBind x fun y =>
        (OracleComp.pure (y, 0 + 1) : OracleComp ByteAns (Digest × ℕ))) l r l' := h
    rw [outcome_queryBind_of_fresh hn] at h'
    obtain ⟨y, hy⟩ := h'
    obtain ⟨rfl, rfl⟩ := hy
    apply hE
    simp

/-- **A salted query repeats a key with probability at most `|l| / card Salt`** over the uniform
salt table, its salt being one coordinate of the table and its key injective in the salt. -/
theorem avg_nfP_saltedQuery_le {nF H L : ℕ} (key : Wire.Salt → DomainSep.KeyedInput)
    (hkey : Function.Injective key) (k : Fin (nF + 3)) (h : Fin H) (j : Fin L)
    (l : Log ByteAns) :
    avg (fun σ : SaltRnd nF H L =>
      nfP (OracleComp.query (key (σ k h j)) : OracleComp ByteAns Digest) l) ≤
      (l.length : ℝ) / Fintype.card Wire.Salt := by
  refine (avg_mono fun σ : SaltRnd nF H L => nfP_query_le (key (σ k h j)) l).trans ?_
  rw [avg_saltRnd_eval k h j (fun s => indR (key s ∈ l.keys))]
  have hex := avg_ind_exists_le (R := Wire.Salt) l.keys (fun x s => key s = x) fun x _ =>
    (avg_indicator (fun s => key s = x)).symm.trans_le (avg_salt_hit_le key hkey x)
  refine le_trans (avg_mono fun s => ?_) (hex.trans ?_)
  · by_cases hm : key s ∈ l.keys
    · rw [indR_of hm, ite_eq_left ⟨_, hm, rfl⟩]
    · rw [indR_of_not hm]
      split <;> norm_num
  · have hk : (l.keys.length : ℝ) = l.length := by simp [List.keys]
    rw [hk, mul_one_div]

end Query

end CertiFri.Zk.WholeProof
