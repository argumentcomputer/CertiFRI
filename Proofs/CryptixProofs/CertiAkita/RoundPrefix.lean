import CryptixProofs.CertiAkita.ComparedRounds

/-!
# Reconstructing sum-check comparisons at a challenge prefix

A comparison needs the original tables, the already completed rounds
and the current prover message. It has no access to the next scalar or
any later messages. The honest target at a prefix is the true sum on
the folded tables. The executable one-round identities justify this
replacement even when every message on the other side is arbitrary.
-/

namespace Cryptix.CertiAkita.Sumcheck

variable {q : ℕ} [NeZero q]

/-- Replay the supplied range prefix starting at any left target.
An exhausted equality vector gives a pair whose targets already agree. -/
private def rangeFrom : List (Fin q) → Fin q → (ℕ → Fin q) →
    List (RangeMsg q × Fin q) → RangeMsg q → RoundPair q
  | [], _, _, _, msg => .range msg msg 0 0 0
  | u :: tau, s, table, [], msg =>
    .range msg (rangeRound tau table) u s (mle (u :: tau) (fun i => table i * (table i - 2)))
  | u :: tau, s, table, (a,r) :: pre, msg =>
    rangeFrom tau (a.next u r s) (bindBit r table) pre msg

/-- The range sum-check verifier starts with the target zero. -/
def rangeAt (tau : List (Fin q)) (table : ℕ → Fin q)
    (pre : List (RangeMsg q × Fin q)) (msg : RangeMsg q) : RoundPair q :=
  rangeFrom tau 0 table pre msg

/-- The original number of fused rounds fixes the honest sum dimension.
An exhausted round count gives a pair whose targets already agree. -/
def fusedAt : ℕ → Fin q → (ℕ → Fin q) → (ℕ → Fin q) → (ℕ → Fin q) →
    List (FusedMsg q × Fin q) → FusedMsg q → RoundPair q
  | 0, _, _, _, _, _, msg => .fused msg msg 0 0
  | n+1, s, w, m, a, [], msg =>
    .fused msg (fusedRound n w m a) s
      (cubeSum (n+1) (fun i => w i * m i + a i * mapped (w i)))
  | n+1, s, w, m, a, (b,r) :: pre, msg =>
    fusedAt n (b.next r s) (bindBit r w) (bindBit r m) (bindBit r a) pre msg

private theorem rangeFrom_mem (tau rs : List (Fin q)) (left : List (RangeMsg q))
    (s : Fin q) (table : ℕ → Fin q) (p : RoundPair q × Fin q)
    (hp : p ∈ rangeTrace tau rs left (proveRange tau rs table) s
      (mle tau (fun i => table i * (table i - 2)))) :
    ∃ pre msg post, left.zip rs = pre ++ (msg,p.2) :: post ∧
      rangeFrom tau s table pre msg = p.1 := by
  induction rs generalizing tau left s table with
  | nil => cases tau <;> simp [rangeTrace] at hp
  | cons r rs ih =>
    cases tau with
    | nil => simp [rangeTrace] at hp
    | cons u tau =>
      cases left with
      | nil => simp [rangeTrace] at hp
      | cons a left =>
        rw [proveRange, rangeTrace] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨[], a, left.zip rs, rfl, rfl⟩
        · rw [rangeRound_next] at hp
          obtain ⟨pre, msg, post, hzip, pair⟩ := ih _ _ _ _ hp
          refine ⟨(a,r) :: pre, msg, post, ?_, pair⟩
          rw [List.zip_cons_cons, hzip, List.cons_append]

private theorem fusedAt_mem (rs : List (Fin q)) (left : List (FusedMsg q))
    (s : Fin q) (w m a : ℕ → Fin q) (p : RoundPair q × Fin q)
    (hp : p ∈ fusedTrace rs left (proveFused rs w m a) s
      (cubeSum rs.length (fun i => w i * m i + a i * mapped (w i)))) :
    ∃ pre msg post, left.zip rs = pre ++ (msg,p.2) :: post ∧
      fusedAt rs.length s w m a pre msg = p.1 := by
  induction rs generalizing left s w m a with
  | nil => simp [fusedTrace] at hp
  | cons r rs ih =>
    cases left with
    | nil => simp [fusedTrace] at hp
    | cons b left =>
      rw [proveFused, fusedTrace, List.length_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨[], b, left.zip rs, rfl, rfl⟩
      · rw [fusedRound_next] at hp
        obtain ⟨pre, msg, post, hzip, pair⟩ := ih _ _ _ _ _ hp
        refine ⟨(b,r) :: pre, msg, post, ?_, pair⟩
        rw [List.zip_cons_cons, hzip, List.cons_append]

/-- A range meeting is witnessed by a comparison computed before the
current challenge. This implication needs no length or alignment premise. -/
theorem rangeAt_hit (tau rs : List (Fin q)) (left : List (RangeMsg q)) (table : ℕ → Fin q)
    (h : FirstHit (rangeTrace tau rs left (proveRange tau rs table) 0
      (mle tau (fun i => table i * (table i - 2))))) :
    ∃ pre msg z post, left.zip rs = pre ++ (msg,z) :: post ∧ (rangeAt tau table pre msg).hit z := by
  obtain ⟨p, hp, hit⟩ := h.mem
  obtain ⟨pre, msg, post, hzip, pair⟩ := rangeFrom_mem tau rs left 0 table p hp
  exact ⟨pre, msg, p.2, post, hzip, by rw [rangeAt, pair]; exact hit⟩

/-- A fused meeting is witnessed by a comparison computed from the total
number of rounds, the initial target, the tables and the visible prefix. -/
theorem fusedAt_hit (rs : List (Fin q)) (left : List (FusedMsg q))
    (s : Fin q) (w m a : ℕ → Fin q)
    (h : FirstHit (fusedTrace rs left (proveFused rs w m a) s
      (cubeSum rs.length (fun i => w i * m i + a i * mapped (w i))))) :
    ∃ pre msg z post, left.zip rs = pre ++ (msg,z) :: post ∧
      (fusedAt rs.length s w m a pre msg).hit z := by
  obtain ⟨p, hp, hit⟩ := h.mem
  obtain ⟨pre, msg, post, hzip, pair⟩ := fusedAt_mem rs left s w m a p hp
  exact ⟨pre, msg, p.2, post, hzip, by rw [pair]; exact hit⟩

end Cryptix.CertiAkita.Sumcheck
