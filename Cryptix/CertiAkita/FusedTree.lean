import Cryptix.CertiAkita.FoldRows
import Cryptix.CertiAkita.Packing
import Cryptix.CertiAkita.Protocol

/-!
# Recovering exact rows from Boolean fused sum-check trees

A message depends only on the coordinates already drawn. The two children
of each node share its compressed cubic. All leaves use one fixed witness
table. Setting both range weights to zero isolates the linear relation.
This deterministic test presupposes a complete family of transcripts. It
does not explain how a prover's responses could supply that family.
-/

namespace Cryptix.CertiAkita.FusedTree

open Sumcheck

variable {q : Nat} [NeZero q]

/-- Paths use the same low-bit-first order as `mle`. -/
def vertices (q : Nat) [NeZero q] : Nat → List (List (Fin q))
  | 0 => [[]]
  | n+1 => (vertices q n).map (0 :: ·) ++ (vertices q n).map (1 :: ·)

theorem vertex_length {rs : List (Fin q)} {n : Nat} (h : rs ∈ vertices q n) :
    rs.length = n := by
  induction n generalizing rs with
  | zero => simp [vertices] at h; simp [h]
  | succ n ih =>
    simp only [vertices, List.mem_append, List.mem_map] at h
    rcases h with ⟨xs,hx,rfl⟩ | ⟨xs,hx,rfl⟩ <;> simp [ih hx]

/-- Only prefixes shorter than the tree depth are queried. -/
abbrev Tree (q : Nat) := List (Fin q) → FusedMsg q

def path : Tree q → List (Fin q) → List (FusedMsg q)
  | _, [] => []
  | t, r :: rs => t [] :: path (fun pre => t (r :: pre)) rs

def allLeaves (n : Nat) (w m : Nat → Fin q) (target : Fin q) (t : Tree q) : Bool :=
  (vertices q n).all fun rs =>
    checkFused rs (path t rs) target (mle rs w) (mle rs m) 0

/-- Two accepting children fix the parent target by the compressed
message's endpoint identity. The two subtrees can differ arbitrarily. -/
theorem sum_eq (n : Nat) (w m : Nat → Fin q) (target : Fin q) (t : Tree q)
    (ok : allLeaves n w m target t = true) :
    cubeSum n (fun i => w i * m i) = target := by
  induction n generalizing w m target t with
  | zero =>
    simp [allLeaves, vertices, checkFused, path, mle, Fin.zero_mul] at ok
    exact ok.symm
  | succ n ih =>
    unfold allLeaves at ok
    rw [vertices, List.all_append, Bool.and_eq_true, List.all_map, List.all_map] at ok
    have left := ih (bindBit 0 w) (bindBit 0 m) ((t []).next 0 target)
      (fun pre => t (0 :: pre)) ok.1
    have right := ih (bindBit 1 w) (bindBit 1 m) ((t []).next 1 target)
      (fun pre => t (1 :: pre)) ok.2
    have joined := (t []).endpoints target
    rw [← left, ← right, ← (linear_cubeSum n).add] at joined
    simpa [bindBit, lerp, cubeSum, show (1 : Fin q) - 0 = 1 by grind only,
      Fin.zero_mul, Fin.one_mul] using joined

/-- An honest prover's message can be generated from each prefix alone. -/
def honest (n : Nat) (w m a : Nat → Fin q) : Tree q :=
  fun pre => fusedRound (n - (pre.length + 1)) (Packing.collapse pre w)
    (Packing.collapse pre m) (Packing.collapse pre a)

theorem honest_path (rs : List (Fin q)) (w m a : Nat → Fin q) :
    path (honest rs.length w m a) rs = proveFused rs w m a := by
  induction rs generalizing w m a with
  | nil => rfl
  | cons r rs ih =>
    rw [path, proveFused, ← ih]
    simp [honest, Packing.collapse]
    rfl

private theorem mle_zero (rs : List (Fin q)) : mle rs (fun _ => 0) = 0 :=
  (linear_mle rs (fun i x => x i) (fun _ _ _ _ => rfl)).zero

theorem allLeaves_honest (n : Nat) (w m : Nat → Fin q) :
    allLeaves n w m (cubeSum n (fun i => w i * m i)) (honest n w m (fun _ => 0)) = true := by
  apply List.all_eq_true.mpr
  intro rs hrs
  rw [← vertex_length hrs, honest_path]
  simpa [mle_zero, Fin.zero_mul] using checkFused_complete rs w m (fun _ => 0)

/-- Little-endian Boolean selector of the public row. -/
def bits (q : Nat) [NeZero q] : Nat → Nat → List (Fin q)
  | 0, _ => []
  | n+1, i => (if i % 2 = 0 then 0 else 1) :: bits q n (i/2)

theorem select (n i : Nat) (hi : i < 2^n) (f : Nat → Fin q) : mle (bits q n i) f = f i := by
  induction n generalizing i f with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [bits, mle, this]
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    rw [bits, mle, ih _ (by omega)]
    unfold bindBit lerp
    split
    · simp [show 2*(i/2) = i by omega, show (1 : Fin q) - 0 = 1 by grind only,
        Fin.zero_mul, Fin.one_mul]
    · simp [show 2*(i/2)+1 = i by omega, Fin.zero_mul, Fin.one_mul]

variable (p : Params q) (cm op : R q) (r : Point q) (v : Fin q)
  (c : Nat → R q) (α : Fin q) (i : Nat) (w : Nat → Fin q) (t : Tree q)

/-- This is the fused verifier's leaf computation at the selected
parameters. The statement and the witness are fixed across all leaves. -/
def leaf (rs : List (Fin q)) : Bool :=
  checkFused rs (path t rs) (mle (bits q 4 i) (Params.target cm op v α))
    (mle rs w) (p.batch r c α (bits q 4 i) (weight rs)) 0

def check : Bool := (vertices q (p.tail+2)).all (leaf p cm op r v c α i w t)

/-- Specialize the actual verifier without any assumptions on unused
messages, the previous sum-check or the terminal challenge. -/
theorem verifyFused_eq (rs : List (Fin q)) (d : Coins q) (π : Proof q)
    (hc : d.root = c) (ha : d.alpha = α) (ht : d.tau1 = bits q 4 i)
    (hg : d.gamma = 0) (hz : d.zetaBin = 0) (hr : d.finalPoint.coords = rs)
    (ho : π.opening = op) (hm : π.fused = path t rs) (hw : π.wClaim = mle rs w) :
    p.verifyFused cm r v d π = leaf p cm op r v c α i w t rs := by
  have hwgt : p.weights d = fun _ => 0 := by
    funext j
    simp [Params.weights, fusedWeight, hg, hz, Fin.zero_mul]
  simp [Params.verifyFused, leaf, hc, ha, ht, hg, hr, ho, hm, hw, hwgt, mle_zero, Fin.zero_mul]

private theorem check_eq :
    check p cm op r v c α i w t =
    allLeaves (p.tail+2) w (fun j => p.batch r c α (bits q 4 i) (basis j))
      (mle (bits q 4 i) (Params.target cm op v α)) t := by
  simp only [check, allLeaves, (p.batch_linear r c α (bits q 4 i)).eval_columns]
  rfl

theorem row_eq (hi : i < 9) (hw : ∀ j, 2^(p.tail+2) ≤ j → w j = 0)
    (ok : check p cm op r v c α i w t = true) :
    p.row r c α i w = Params.target cm op v α i := by
  rw [check_eq] at ok
  have h := sum_eq _ _ _ _ _ ok
  rw [(p.batch_linear r c α (bits q 4 i)).expand _ _ hw, Params.batch, select 4 i (by omega),
    select 4 i (by omega)] at h
  exact h

/-- Any family of whole accepted transcripts with the given shared
prefix messages and common terminal table forces the selected row. -/
theorem row_of_verify (hi : i < 9) (hw : ∀ j, 2^(p.tail+2) ≤ j → w j = 0)
    (accepted : ∀ rs ∈ vertices q (p.tail+2), ∃ (d : Coins q) (π : Proof q),
      d.root = c ∧ d.alpha = α ∧ d.tau1 = bits q 4 i ∧
      d.gamma = 0 ∧ d.zetaBin = 0 ∧ d.finalPoint.coords = rs ∧
      π.opening = op ∧ π.fused = path t rs ∧ π.wClaim = mle rs w ∧
      p.verify cm r v d π = true) :
    p.row r c α i w = Params.target cm op v α i := by
  apply row_eq p cm op r v c α i w t hi hw
  apply List.all_eq_true.mpr
  intro rs hrs
  obtain ⟨d,π,hc,ha,ht,hg,hz,hr,ho,hm,he,h⟩ := accepted rs hrs
  rw [← verifyFused_eq p cm op r v c α i w t rs d π hc ha ht hg hz hr ho hm he]
  simp only [Params.verify, Bool.and_eq_true] at h
  exact h.1.2

def honestRow : Tree q :=
  honest (p.tail+2) w (fun j => p.batch r c α (bits q 4 i) (basis j)) (fun _ => 0)

theorem check_honest (hi : i < 9) (hw : ∀ j, 2^(p.tail+2) ≤ j → w j = 0)
    (h : p.row r c α i w = Params.target cm op v α i) :
    check p cm op r v c α i w (honestRow p r c α i w) = true := by
  rw [check_eq, honestRow]
  have ht : cubeSum (p.tail+2) (fun j => w j * p.batch r c α (bits q 4 i) (basis j)) =
      mle (bits q 4 i) (Params.target cm op v α) := by
    rw [(p.batch_linear r c α (bits q 4 i)).expand _ _ hw, Params.batch,
      select 4 i (by omega), select 4 i (by omega)]
    exact h
  rw [← ht]
  exact allLeaves_honest _ _ _

theorem row_iff (hi : i < 9) (hw : ∀ j, 2^(p.tail+2) ≤ j → w j = 0) :
    (∃ tree, check p cm op r v c α i w tree = true) ↔
      p.row r c α i w = Params.target cm op v α i := by
  constructor
  · rintro ⟨tree, ok⟩
    exact row_eq p cm op r v c α i w tree hi hw ok
  · intro h
    exact ⟨_, check_honest p cm op r v c α i w hi hw h⟩

/-! ## All nine rows at the four ring evaluation points -/

open FoldExtract

variable (st : Statement q) (d : Challenge p) (table : FoldRows.Table p)

def Checked : Prop :=
  2 < q ∧ p.Covers ∧ st.r.blocks.length = p.vars ∧ FoldRows.Canonical p table ∧
  (∀ j, Small st.cap (FoldRows.response p table j)) ∧
  (∀ i : Fin 9, ∀ a ∈ FoldRows.points q, ∃ tree,
    check p st.cm st.op st.r st.v (coeff p d) a i.val (FoldRows.read p table) tree = true)

private theorem read_past (j : Nat) (hj : 2^(p.tail+2) ≤ j) : FoldRows.read p table j = 0 := by
  simp [FoldRows.read, Nat.not_lt.mpr hj]

theorem checked_iff : Checked p st d table ↔ FoldRows.Checked p st d table := by
  have h (j : Fin 9) (a : Fin q) :=
    row_iff p st.cm st.op st.r st.v (coeff p d) a j.val (FoldRows.read p table)
      j.isLt (read_past p table)
  simp only [Checked, FoldRows.Checked, h]

abbrev Family (q : Nat) := Fin 9 → Fin q → Tree q

/-- A supplied family is checked solely at its scheduled coordinates. -/
def accepts (trees : Family q) : Prop :=
  2 < q ∧ p.Covers ∧ st.r.blocks.length = p.vars ∧ FoldRows.Canonical p table ∧
  (∀ j, Small st.cap (FoldRows.response p table j)) ∧
  (∀ i : Fin 9, ∀ a ∈ FoldRows.points q,
    check p st.cm st.op st.r st.v (coeff p d) a i.val (FoldRows.read p table) (trees i a) = true)

instance (trees : Family q) : Decidable (accepts p st d table trees) := by
  unfold accepts
  infer_instance

theorem accepts_iff : (∃ trees, accepts p st d table trees) ↔ Checked p st d table := by
  constructor
  · rintro ⟨trees, hq, hc, hr, hcanon, hcap, ok⟩
    exact ⟨hq, hc, hr, hcanon, hcap, fun i a ha => ⟨trees i a, ok i a ha⟩⟩
  · intro h
    obtain ⟨hq, hc, hr, hcanon, hcap, ok⟩ := (checked_iff p st d table).mp h
    refine ⟨fun j a => honestRow p st.r (coeff p d) a j.val (FoldRows.read p table),
      hq, hc, hr, hcanon, hcap, ?_⟩
    intro j a ha
    exact check_honest p st.cm st.op st.r st.v (coeff p d) a j.val (FoldRows.read p table)
      j.isLt (read_past p table) (ok j a ha)

end Cryptix.CertiAkita.FusedTree
