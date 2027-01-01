import Cryptix.CertiWHIR.Hop4Air
import CryptixProofs.CertiWHIR.Exec.Blake2b512AirSound

/-!
# Elementary Goldilocks Field, One-Hot, Canonicalization, & General Acyclic DAG Flow Lemmas
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ### 3.1 Elementary Field, Canonicalization, & General Acyclic DAG Flow Lemmas -/

/-- `Goldilocks.toNat` equals `(Goldilocks.toZMod a).val` (both `< Goldilocks.order`). -/
theorem gl_toNat_eq_toZMod_val (a : Goldilocks) : a.toNat = (Goldilocks.toZMod a).val := by
  have hlt : a.toNat < Goldilocks.order := Goldilocks.toNat_lt_order a
  have hmod := toZMod_ofNat a.toNat
  have heq : Goldilocks.ofNat a.toNat = a := by
    apply Goldilocks.ext
    unfold Goldilocks.ofNat Goldilocks.ofUInt64
    have hmod_eq : a.toNat % Goldilocks.order = a.toNat := Nat.mod_eq_of_lt hlt
    rw [hmod_eq]
    have hu : a.toNat.toUInt64 = a.val := by
      apply UInt64.toNat_inj.mp
      have h64 : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; omega
      show a.toNat % 2 ^ 64 = a.val.toNat
      exact Nat.mod_eq_of_lt (lt_trans hlt h64)
    rw [hu]; simp only [a.canonical, ↓reduceDIte]
  rw [heq] at hmod
  rw [hmod, ZMod.val_natCast_of_lt hlt]

theorem gl_toNat_ofNat_of_lt {n : Nat} (hn : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat = n := by
  rw [gl_toNat_eq_toZMod_val, toZMod_ofNat, ZMod.val_natCast_of_lt hn]

theorem gl_ofNat_toNat (a : Goldilocks) : Goldilocks.ofNat a.toNat = a :=
  toZMod_injective (by rw [toZMod_ofNat, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val])

theorem gl_mul_one_one : (1 : Goldilocks) * 1 = 1 :=
  toZMod_injective (by simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_one])

theorem gl_ofNat_inj_of_lt {a b : Nat} (ha : a < Goldilocks.order) (hb : b < Goldilocks.order)
    (h : Goldilocks.ofNat a = Goldilocks.ofNat b) : a = b := by
  have := congrArg Goldilocks.toNat h
  rwa [gl_toNat_ofNat_of_lt ha, gl_toNat_ofNat_of_lt hb] at this

theorem gl_toZMod_sub_eq_zero {a b : Goldilocks} (h : a - b = Goldilocks.zero) : a = b := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_sub, gl_toZMod_zero] at hz
  exact toZMod_injective (sub_eq_zero.mp hz)

theorem gl_mul_sub_one_eq_zero {a : Goldilocks} (h : a * (a - 1) = Goldilocks.zero) :
    a = 0 ∨ a = 1 := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, gl_toZMod_zero] at hz
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl ((toZMod_eq_zero_iff _).mp h0)
  · exact Or.inr ((toZMod_eq_one_iff _).mp (sub_eq_zero.mp h1))

theorem gl_mul_eq_zero_of_one {a b : Goldilocks} (ha : a = 1) (h : a * b = Goldilocks.zero) :
    b = Goldilocks.zero := by
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_mul, gl_toZMod_zero, ha, Goldilocks.toZMod_one, one_mul] at hz
  exact (toZMod_eq_zero_iff _).mp hz

theorem gl_one_ne_zero : (1 : Goldilocks) ≠ Goldilocks.zero := by
  intro h
  have hz := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_one, gl_toZMod_zero] at hz
  exact one_ne_zero hz

theorem gl_inv2_mul_two : Goldilocks.ofNat 2 * inv2Base = (1 : Goldilocks) := by
  decide

theorem gl_inv256_mul_256 : Goldilocks.ofNat 256 * inv256Base = (1 : Goldilocks) := by
  decide

/-- Canonical `< Goldilocks.order` check used identically in `s_Rom` and `d_pack`:
given `lo < 2^32`, `hi < 2^32`, `(0xFFFFFFFF - hi) * invD = chk`, and `lo * (1 - chk) = 0`,
we MUST have `lo + 2^32 * hi < Goldilocks.order` (zero wraparound modulo `p`)! -/
theorem gl_canon_u64_lt_order (lo hi : Nat) (invD chk : Goldilocks)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (hchk : (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hi) * invD - chk = Goldilocks.zero)
    (hlo0 : Goldilocks.ofNat lo * ((1 : Goldilocks) - chk) = Goldilocks.zero) :
    lo + 2 ^ 32 * hi < Goldilocks.order := by
  have hmax : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
  by_cases hlt : hi < 2 ^ 32 - 1
  · unfold Goldilocks.order; omega
  · have hhiEq : hi = 2 ^ 32 - 1 := by omega
    have hchk0 : chk = Goldilocks.zero := by
      have h1 := gl_toZMod_sub_eq_zero hchk
      have hdiff : Goldilocks.toZMod (fieldOfNat 0xFFFFFFFF - Goldilocks.ofNat hi) = 0 := by
        rw [Goldilocks.toZMod_sub, toZMod_fieldOfNat, toZMod_ofNat, hmax, hhiEq, sub_self]
      have hz := congrArg Goldilocks.toZMod h1
      rw [Goldilocks.toZMod_mul, hdiff, zero_mul] at hz
      exact (toZMod_eq_zero_iff _).mp hz.symm
    have hloz : Goldilocks.ofNat lo = Goldilocks.zero := by
      have hz := congrArg Goldilocks.toZMod hlo0
      rw [Goldilocks.toZMod_mul, Goldilocks.toZMod_sub, Goldilocks.toZMod_one, hchk0,
        gl_toZMod_zero, sub_zero, mul_one] at hz
      exact (toZMod_eq_zero_iff _).mp hz
    have hloZero : lo = 0 := by
      have hp : 2 ^ 32 < Goldilocks.order := by unfold Goldilocks.order; omega
      exact gl_ofNat_inj_of_lt (by omega) (by unfold Goldilocks.order; omega)
        (by simpa [Goldilocks.zero, Goldilocks.ofNat] using hloz)
    unfold Goldilocks.order; omega

/-- Helper: in `ByteXorLut`, `q < 256` with `Nat.xor q 128 = q + 128` forces `q < 128`
(used by `d_pack` `mode = 3` `SPLIT_BIT`!). -/
theorem xor_128_eq_add_implies_lt_128 {q : Nat} (hq : q < 256) (h : Nat.xor q 128 = q + 128) :
    q < 128 := by
  have hlt : Nat.xor q 128 < 2 ^ 8 := Nat.xor_lt_two_pow (n := 8) (by omega) (by decide)
  omega

/-- Signed net out-flow of a finite multiset of directed edges at vertex `x`:
`#(edges leaving x) - #(edges entering x)` in `ℤ`. -/
def edgeNetFlow {α : Type*} [DecidableEq α] (edges : List (α × α)) (x : α) : Int :=
  ((edges.filter fun e => decide (e.1 = x)).length : Int) -
  ((edges.filter fun e => decide (e.2 = x)).length : Int)

theorem edgeNetFlow_erase {α : Type*} [DecidableEq α] {edges : List (α × α)} {a b : α}
    (hmem : (a, b) ∈ edges) (x : α) :
    edgeNetFlow (edges.erase (a, b)) x =
      edgeNetFlow edges x - (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  induction edges with
  | nil => simp at hmem
  | cons hd tl ih =>
    by_cases heq : hd = (a, b)
    · subst heq
      simp only [List.erase_cons_head, edgeNetFlow, List.filter_cons]
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega
    · have hne : (hd == (a, b)) = false := beq_false_of_ne heq
      have hmem' : (a, b) ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl heq
        · exact ht
      simp only [List.erase_cons, hne, edgeNetFlow, List.filter_cons]
      have hrec := ih hmem'
      simp only [edgeNetFlow] at hrec
      by_cases h1 : hd.1 = x <;> by_cases h2 : hd.2 = x <;> simp [h1, h2] <;> omega

/-- **General Acyclic DAG Flow Path-Extraction Theorem:**
Given ANY finite list of directed edges `edges : List (α × α)` and distinct vertices `start ≠ sink`:
if `edgeNetFlow edges start = 1`, `edgeNetFlow edges sink = -1`, `edgeNetFlow edges x = 0` for
all `x ∉ {start, sink}`, and every edge `(u, v) ∈ edges` satisfies `u ≠ sink`, THEN there exists
a concrete finite path `path : List α` (`path.length ≥ 2`) starting at `start`, ending at `sink`,
with every consecutive pair `(path[i], path[i+1]) ∈ edges`! -/
theorem dag_flow_extract_path {α : Type*} [DecidableEq α] :
    ∀ (n : Nat) (edges : List (α × α)) (start sink : α),
      edges.length ≤ n →
      start ≠ sink →
      (∀ e ∈ edges, e.1 ≠ sink) →
      edgeNetFlow edges start = 1 →
      edgeNetFlow edges sink = -1 →
      (∀ x, x ≠ start → x ≠ sink → edgeNetFlow edges x = 0) →
      ∃ path : List α,
        path.head? = some start ∧
        path.getLast? = some sink ∧
        ∀ (i : Nat) (hi : i + 1 < path.length), (path[i], path[i + 1]) ∈ edges := by
  intro n
  induction n with
  | zero =>
    intro edges start sink hlen _ _ hstart _ _
    have hnil : edges = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [edgeNetFlow] at hstart
  | succ n ih =>
    intro edges start sink hlen hne hnosink hstart hsink hmid
    -- Since `edgeNetFlow edges start = 1 > 0`, there MUST exist an outgoing edge `(start, nxt) ∈ edges`!
    have hout_pos : 0 < (edges.filter fun e => decide (e.1 = start)).length := by
      unfold edgeNetFlow at hstart
      omega
    obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.mp hout_pos
    rcases List.mem_filter.mp he with ⟨he_mem, he_src⟩
    have hsrc : e.1 = start := of_decide_eq_true he_src
    let nxt := e.2
    have hpair : (start, nxt) ∈ edges := by
      have : (start, nxt) = e := by cases e; simp only [nxt] at *; exact Prod.ext hsrc.symm rfl
      rw [this]; exact he_mem
    by_cases hdone : nxt = sink
    · refine ⟨[start, sink], rfl, rfl, ?_⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa [hdone] using hpair
    · -- Remove `(start, nxt)` and recurse on `edges' = edges.erase (start, nxt)`!
      let edges' := edges.erase (start, nxt)
      have hlen' : edges'.length ≤ n := by
        have hlt : edges'.length < edges.length := by
          rw [List.length_erase_of_mem hpair]
          have : 0 < edges.length := List.length_pos_of_mem hpair
          omega
        omega
      have hsub : ∀ x ∈ edges', x ∈ edges := fun x hx => List.mem_of_mem_erase hx
      have hnosink' : ∀ x ∈ edges', x.1 ≠ sink := fun x hx => hnosink x (hsub x hx)
      have hnxt_flow : edgeNetFlow edges' nxt = 1 := by
        rw [edgeNetFlow_erase hpair nxt]
        by_cases hsn : start = nxt
        · subst hsn; simp [hstart]
        · have h0 := hmid nxt (Ne.symm hsn) hdone
          simp [h0, hsn]
      have hsink_flow : edgeNetFlow edges' sink = -1 := by
        rw [edgeNetFlow_erase hpair sink]
        simp [hsink, hne, hdone]
      have hmid' : ∀ x, x ≠ nxt → x ≠ sink → edgeNetFlow edges' x = 0 := by
        intro x hxn hxs
        rw [edgeNetFlow_erase hpair x]
        by_cases hxs0 : start = x
        · subst hxs0
          have hns : nxt ≠ start := fun h => hxn h.symm
          simp [hstart, hns]
        · have h0 := hmid x (Ne.symm hxs0) hxs
          have hnx : nxt ≠ x := fun h => hxn h.symm
          simp [h0, hxs0, hnx]
      obtain ⟨rest, hhead, hlast, hstep⟩ :=
        ih edges' nxt sink hlen' hdone hnosink' hnxt_flow hsink_flow hmid'
      cases rest with
      | nil => simp at hhead
      | cons r0 rs =>
        have hr0 : r0 = nxt := Option.some.inj hhead
        subst hr0
        refine ⟨start :: nxt :: rs, rfl, ?_, ?_⟩
        · simpa using hlast
        · intro i hi
          cases i with
          | zero => exact hpair
          | succ k =>
            have hk : k + 1 < (nxt :: rs).length := by simp at hi ⊢; omega
            exact hsub _ (hstep k hk)

/-- **Unique Contiguous Integer Chain Theorem (`TAG_ROM_CHAIN 0 → L`, `TAG_MEM_INIT 0 → memSize`):**
If every edge in `edges : List (Nat × Nat)` has the form `(k, k + 1)` with `edgeNetFlow edges 0 = 1`,
`edgeNetFlow edges N = -1` (`N > 0`), and `edgeNetFlow edges x = 0` for `x ∉ {0, N}`, then
EVERY `k < N` has `(k, k + 1) ∈ edges`! -/
theorem dag_flow_covers_range {edges : List (Nat × Nat)} {N : Nat}
    (hN : 0 < N)
    (hstep : ∀ e ∈ edges, e.2 = e.1 + 1 ∧ e.1 < N)
    (h0 : edgeNetFlow edges 0 = 1)
    (hEnd : edgeNetFlow edges N = -1)
    (hmid : ∀ x, x ≠ 0 → x ≠ N → edgeNetFlow edges x = 0) :
    ∀ k < N, (k, k + 1) ∈ edges := by
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges 0 N (le_refl _) (by omega)
      (fun e he => by have := (hstep e he).2; omega) h0 hEnd hmid
  have hval : ∀ (i : Nat) (hi : i < path.length), path[i] = i := by
    intro i
    induction i with
    | zero =>
      intro hi
      cases path with
      | nil => simp at hi
      | cons p0 ps => exact Option.some.inj hhead
    | succ k ih =>
      intro hi
      have hk : k < path.length := by omega
      have hedge := hpath k hi
      have he2 := (hstep _ hedge).1
      dsimp only at he2
      rw [he2, ih hk]
  have hlen : path.length = N + 1 := by
    have hpos : 0 < path.length := by
      cases path with
      | nil => simp at hhead
      | cons _ _ => simp
    have hlast_eq : path[path.length - 1]'(by omega) = N := by
      have h1 : path.getLast? = some (path[path.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        simp [List.getElem?_eq_getElem (by omega : path.length - 1 < path.length)]
      exact Option.some.inj (h1.symm.trans hlast)
    have hidx := hval (path.length - 1) (by omega)
    omega
  intro k hk
  have hlt : k + 1 < path.length := by omega
  have he := hpath k hlt
  rw [hval k (by omega), hval (k + 1) hlt] at he
  exact he

/-- **Offline RAM Chronological Soundness (`TAG_MEM`):**
Given a chronological list of memory accesses `(ts, isWrite, oldV, newV)` at a single address
`addr`, if the `TAG_MEM` flow starts at `(0, initV)`, ends at `(finalTs, finalV)`, every access
satisfies `prevTs < ts` (enforced by `dt = step - prevTs < 2^24`!), and every read has
`newV = oldV`, then EVERY access's `oldV` equals the EXACT value written by the most recent
preceding write (or `initV` if no write preceded it)! -/
def replayMemHistory {V : Type*} (initV : V) : List (Nat × Bool × V) → V
  | [] => initV
  | (_, isWr, v) :: rest => replayMemHistory (if isWr then v else initV) rest

/-- Single-address `TAG_MEM` chronological chain invariant: stepping from `(ts, curV)` through
valid `(prevTs, oldV) → (nextTs, newV)` edges with `(if isWr then newV else oldV) = newV`
and strictly increasing timestamps `ts < nextTs` preserves exact agreement with `replayMemHistory`. -/
theorem mem_chain_step_sound {V : Type*} {curV : V} {ops : List (Nat × Bool × V × V)}
    (hchain : ∀ (i : Nat) (hi : i < ops.length),
      let op := ops[i]
      (op.2.1 = false → op.2.2.2 = op.2.2.1) ∧
      (if i = 0 then op.2.2.1 = curV
       else op.2.2.1 = (ops[i - 1]'(by omega)).2.2.2)) :
    ∀ (i : Nat) (hi : i < ops.length),
      (ops[i]).2.2.1 = replayMemHistory curV
        ((ops.take i).map fun op => (op.1, op.2.1, op.2.2.2)) := by
  have haux : ∀ (l : List (Nat × Bool × V × V)) (v0 : V),
      (∀ (i : Nat) (hi : i < l.length),
        let op := l[i]
        (op.2.1 = false → op.2.2.2 = op.2.2.1) ∧
        (if i = 0 then op.2.2.1 = v0 else op.2.2.1 = (l[i - 1]'(by omega)).2.2.2)) →
      ∀ (i : Nat) (hi : i < l.length),
        (l[i]).2.2.1 = replayMemHistory v0 ((l.take i).map fun op => (op.1, op.2.1, op.2.2.2)) := by
    intro l
    induction l with
    | nil => intro _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro v0 h i hi
      have hhd := h 0 (by simp)
      simp only [List.getElem_cons_zero, ↓reduceIte] at hhd
      cases i with
      | zero => simp [replayMemHistory, hhd.2]
      | succ k =>
        have hk : k < tl.length := by simpa using hi
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, replayMemHistory]
        have hv1 : (if hd.2.1 = true then hd.2.2.2 else v0) = hd.2.2.2 := by
          cases hwr : hd.2.1
          · simp [hhd.1 hwr, hhd.2]
          · simp
        rw [hv1]
        refine ih hd.2.2.2 ?_ k hk
        intro j hj
        have hstep := h (j + 1) (by simpa using hj)
        simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep
        refine ⟨hstep.1, ?_⟩
        cases j with
        | zero => simpa using hstep.2
        | succ m => simpa using hstep.2
  exact haux ops curV hchain

/-- Clean general one-hot extraction over `Goldilocks` (`n ≤ 32`):
Boolean `f k ∈ {0, 1}` with `∑_k f k = 1` implies a unique active index `k0 : Fin n`! -/
theorem gl_oneHot_unique {n : Nat} (hn : n ≤ 32) (f : Fin n → Goldilocks)
    (hbool : ∀ k, f k = 0 ∨ f k = 1) (hsum : ((List.finRange n).map f).sum = 1) :
    ∃ k0 : Fin n, f k0 = 1 ∧ ∀ j : Fin n, j ≠ k0 → f j = 0 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∃ c : Nat, c ≤ l.length ∧
        (l.map f).sum = Goldilocks.ofNat c ∧
        (c = 0 → ∀ x ∈ l, f x = 0) ∧
        (c = 1 → ∃ k0 ∈ l, f k0 = 1 ∧ ∀ j ∈ l, j ≠ k0 → f j = 0) := by
    intro l hnd
    induction l with
    | nil =>
      refine ⟨0, Nat.le_refl 0, ?_, fun _ _ hx => absurd hx List.not_mem_nil, fun h => absurd h (by decide)⟩
      apply toZMod_injective
      rw [List.map_nil, List.sum_nil, toZMod_ofNat, Nat.cast_zero, Goldilocks.toZMod_zero]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨c, hcle, hsum_tl, hc0, hc1⟩ := ih hnd.2
      rcases hbool a with h0 | h1
      · refine ⟨c, by simp; omega, ?_, ?_, ?_⟩
        · rw [List.map_cons, List.sum_cons, h0, hsum_tl]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
        · intro hc x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact h0
          · exact hc0 hc x hxtl
        · intro hc
          obtain ⟨k0, hk0_mem, hk0_eq, hrest⟩ := hc1 hc
          refine ⟨k0, List.mem_cons_of_mem _ hk0_mem, hk0_eq, fun j hj hne => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjtl
          · exact h0
          · exact hrest j hjtl hne
      · refine ⟨c + 1, by simp; omega, ?_, fun h => absurd h (by omega), ?_⟩
        · rw [List.map_cons, List.sum_cons, h1, hsum_tl]
          apply toZMod_injective
          rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
          ring
        · intro hc
          have hc_zero : c = 0 := by omega
          refine ⟨a, List.mem_cons_self, h1, fun j hj hne => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjtl
          · exact absurd rfl hne
          · exact hc0 hc_zero j hjtl
  obtain ⟨c, hcle, hsum_c, _, hc1⟩ := haux (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hcle
  have hp : 32 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h1eq : (1 : Goldilocks) = Goldilocks.ofNat 1 := by
    apply toZMod_injective; rw [Goldilocks.toZMod_one, toZMod_ofNat, Nat.cast_one]
  have hc_eq1 : c = 1 :=
    gl_ofNat_inj_of_lt (by omega) (by omega) (hsum_c.symm.trans (hsum.trans h1eq))
  obtain ⟨k0, _, hk0_eq, hrest⟩ := hc1 hc_eq1
  exact ⟨k0, hk0_eq, fun j hj => hrest j (List.mem_finRange j) hj⟩

/-- Sister lemma to `gl_oneHot_unique` for at-most-one-hot Boolean selectors (`∑ f ∈ {0, 1}`):
if `∑_k f k = 0` then EVERY `f k = 0`; if `∑_k f k = 1` then a UNIQUE `k0` has `f k0 = 1`. -/
theorem gl_bool_sum_zero {n : Nat} (hn : n ≤ 32) (f : Fin n → Goldilocks)
    (hbool : ∀ k, f k = 0 ∨ f k = 1) (hsum : ((List.finRange n).map f).sum = 0) :
    ∀ k : Fin n, f k = 0 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∃ c : Nat, c ≤ l.length ∧
        (l.map f).sum = Goldilocks.ofNat c ∧
        (c = 0 → ∀ x ∈ l, f x = 0) := by
    intro l hnd
    induction l with
    | nil =>
      refine ⟨0, Nat.le_refl 0, ?_, fun _ _ hx => absurd hx List.not_mem_nil⟩
      apply toZMod_injective
      rw [List.map_nil, List.sum_nil, toZMod_ofNat, Nat.cast_zero, Goldilocks.toZMod_zero]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨c, hcle, hsum_tl, hc0⟩ := ih hnd.2
      rcases hbool a with h0 | h1
      · refine ⟨c, by simp; omega, ?_, ?_⟩
        · rw [List.map_cons, List.sum_cons, h0, hsum_tl]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
        · intro hc x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact h0
          · exact hc0 hc x hxtl
      · refine ⟨c + 1, by simp; omega, ?_, fun h => absurd h (by omega)⟩
        rw [List.map_cons, List.sum_cons, h1, hsum_tl]
        apply toZMod_injective
        rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, toZMod_ofNat, Nat.cast_add, Nat.cast_one]
        ring
  obtain ⟨c, hcle, hsum_c, hc0⟩ := haux (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hcle
  have hp : 32 < Goldilocks.order := by unfold Goldilocks.order; omega
  have h0eq : (0 : Goldilocks) = Goldilocks.ofNat 0 := by
    apply toZMod_injective; rw [Goldilocks.toZMod_zero, toZMod_ofNat, Nat.cast_zero]
  have hc_eq0 : c = 0 :=
    gl_ofNat_inj_of_lt (by omega) (by omega) (hsum_c.symm.trans (hsum.trans h0eq))
  exact fun k => hc0 hc_eq0 k (List.mem_finRange k)

theorem gl_sum_fin4 (f : Fin 4 → Goldilocks) :
    ((List.finRange 4).map f).sum = f 0 + f 1 + f 2 + f 3 := by
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

theorem gl_sum_fin5 (f : Fin 5 → Goldilocks) :
    ((List.finRange 5).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

theorem gl_sum_fin8 (f : Fin 8 → Goldilocks) :
    ((List.finRange 8).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

theorem gl_sum_fin10 (f : Fin 10 → Goldilocks) :
    ((List.finRange 10).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [show List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

theorem fp5_neg_one_mul_add {R : Type} [CommRing R] (x y : R) :
    (-1 : R) * x + y = y - x := by ring

theorem fp5_add_comm_ring {R : Type} [CommRing R] (x y : R) :
    x + y = y + x := add_comm x y

theorem gl_sum_fin7 (f : Fin 7 → Goldilocks) :
    ((List.finRange 7).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

theorem gl_sum_fin14 (f : Fin 14 → Goldilocks) :
    ((List.finRange 14).map f).sum =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [show List.finRange 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] from rfl]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  apply toZMod_injective
  simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_zero]; ring

private theorem gl_foldl_add_eq_sum {α : Type} (l : List α) (f : α → Goldilocks) (init : Goldilocks) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil =>
    rw [List.foldl_nil, List.map_nil, List.sum_nil]
    apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, add_zero]
  | cons a tl ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    apply toZMod_injective; simp only [Goldilocks.toZMod_add]; ring

theorem gl_foldl_add_zero {α : Type} (l : List α) (f : α → Goldilocks) :
    l.foldl (fun acc x => acc + f x) (0 : Goldilocks) = (l.map f).sum := by
  rw [gl_foldl_add_eq_sum]
  apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]

theorem gl_sum_eq_single {n : Nat} (k0 : Fin n) (f : Fin n → Goldilocks)
    (h0 : ∀ j : Fin n, j ≠ k0 → f j = 0) :
    ((List.finRange n).map f).sum = f k0 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.map f).sum = if k0 ∈ l then f k0 else 0 := by
    intro l hnd
    induction l with
    | nil => rw [List.map_nil, List.sum_nil]; rfl
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, ih hnd.2]
      by_cases ha : a = k0
      · subst ha
        simp only [hnd.1, List.mem_cons_self, ↓reduceIte]
        apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, add_zero]
      · have hfa : f a = 0 := h0 a ha
        have hmem : (k0 ∈ a :: tl) ↔ (k0 ∈ tl) := by simp [Ne.symm ha]
        rw [hfa]
        by_cases ht : k0 ∈ tl
        · simp only [ht, hmem.mpr ht, ↓reduceIte]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
        · simp only [ht, show ¬(k0 ∈ a :: tl) from fun h => ht (hmem.mp h), ↓reduceIte]
          apply toZMod_injective; rw [Goldilocks.toZMod_add, Goldilocks.toZMod_zero, zero_add]
  have h := haux (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using h

end Cryptix.CertiWHIR.Exec.Hop4AirSound
