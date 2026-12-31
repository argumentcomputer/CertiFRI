import CryptixProofs.CertiAkita.TerminalByteBound
import CryptixProofs.CertiAkita.JointBounds

/-!
# Successor soundness of the repeated terminal profile

The first oracle implements the tagged one-fold verifier. The second
oracle takes a full terminal context and slot. The same finite quantum
prover can alternate between both domains and select its frame after
all queries. The agreement of the prefix bytes is proved by decoding.
-/

noncomputable section

namespace Cryptix.CertiAkita.TerminalBatch

open OracleReplay
open scoped Classical

variable {q : ℕ} [NeZero q] (p : Params q) (tries k : ℕ)
  {W : Type} (frame : W → Qrom.Frame q)

abbrev First := Tagged.Key p tries → Tagged.Word
abbrev Second := Key p tries × Fin k → Word

def base (w : W) : Qrom.Frame q :=
  {frame w with bytes := TerminalPacket.prefix p tries (frame w).bytes}

def accepted (w : W) (H : First p tries) (G : Second p tries k) : Prop :=
  passes p ((Tagged.plan p tries).oracle H) k (frame w) G

def missing (w : W) (H : First p tries) (G : Second p tries k) : Prop :=
  accepted p tries k frame w H G ∧ ¬hasWitness p ((Tagged.plan p tries).oracle H) (frame w)

def solverFailure (w : W) (H : First p tries) (G : Second p tries k) : Prop :=
  accepted p tries k frame w H G ∧ failedUnit p ((Tagged.plan p tries).oracle H) (frame w)

/-- Charge ambiguity only when a packet passes the augmented check. -/
def conflict (w : W) (H : First p tries) (G : Second p tries k) : Prop :=
  accepted p tries k frame w H G ∧
    Tagged.onAccept p tries (base p tries frame)
      (fun _ a _ => Tagged.ambiguous p (Tagged.rows p a.proof.images)) w H

def failedSuccessor (w : W) (H : First p tries) (G : Second p tries k) : Prop :=
  accepted p tries k frame w H G ∧
    Tagged.onAccept p tries (base p tries frame)
      (fun f a h => ¬Tagged.successor p tries f a h) w H

private def missedComparison (w : W) (H : First p tries) (_ : Second p tries k) :=
  Tagged.onAccept p tries (base p tries frame) (Tagged.mismatch p tries (Tagged.chosen p)) w H

/-- Acceptance of the additional packet always entails canonical
acceptance of the corresponding original prefix. -/
theorem prefix_accepted (w : W) (H : First p tries) (G : Second p tries k)
    (h : accepted p tries k frame w H G) :
    Qrom.accepts p (Tagged.plan p tries) (base p tries frame) w H :=
  (verified_prefix p ((Tagged.plan p tries).oracle H) _ _ _ k G (frame w).bytes h).2

theorem split_packet (w : W) (H : First p tries) (G : Second p tries k)
    (h : failedSuccessor p tries k frame w H G) :
    missing p tries k frame w H G ∨ conflict p tries k frame w H G ∨
      missedComparison p tries k frame w H G := by
  rcases Tagged.split_failure p tries (base p tries frame) w H h.2 with residual | miss
  · obtain ⟨ok,a,enc,rest⟩ := residual
    rcases rest with no | amb
    · refine Or.inl ⟨h.1,?_⟩
      rintro ⟨b,hb,o,weak⟩
      have ha := Wire.decode_encode_opening _ _ _ _ enc
      obtain rfl := Option.some.inj (ha.symm.trans hb)
      exact no ⟨o.table,o,weak,rfl⟩
    · exact Or.inr (Or.inl ⟨h.1,ok,a,enc,amb⟩)
  · exact Or.inr (Or.inr miss)

variable [Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (Key p tries × Fin k) Word W)
  (op : Word → Equiv.Perm Word) (hop : ∀ u, op u (0,0) = u)
  (inv : ∀ u, Function.Involutive (op u)) (Q : ℕ)

include hop in
private theorem comparison_bound (hq : Nat.Prime q) (x₀ : Tagged.Key p tries) :
    A.probability₂ op Q (missedComparison p tries k frame) ≤ Tagged.algebraicError p Q := by
  apply A.left_bound
  intro G
  exact Tagged.mismatch_bound p tries
    (fun s : (Key p tries × Fin k) × Word × W => base p tries frame s.2.2)
    hq (A.left op G) op hop x₀ Q (Tagged.chosen p)

include hop inv

/-- Cost of a missing terminal opening, including adaptive prefix
selection, adaptive nonce selection and indexed quantum access. -/
theorem missing_bound (half : Fin q) (hh : half+half = 1) (width : 2^p.tail ≤ 256) :
    A.probability₂ op Q (missing p tries k frame) ≤ error k Q := by
  apply A.right_bound
  intro H
  exact byte_bound p ((Tagged.plan p tries).oracle H) k
    (fun s : Tagged.Key p tries × Word × W => frame s.2.2) (A.right op Q H)
    op hop inv Q half hh width

theorem missing_bound_128 (hq : Nat.Prime q) (odd : 2 < q)
    (width : 2^p.tail ≤ 256) (hk : 264 ≤ k) :
    A.probability₂ op Q (missing p tries k frame) ≤ (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 :=
  (missing_bound p tries k frame A op hop inv Q _ (TerminalExtract.half_add hq odd) width).trans
    (error_128 Q hk)

/-- An explicit subrange where the terminal estimate is below one.
The adversary makes Q calls per domain. -/
theorem missing_at_64 (hq : Nat.Prime q) (odd : 2 < q)
    (width : 2^p.tail ≤ 256) (hk : 264 ≤ k) (hQ : Q+1 ≤ 2^64) :
    A.probability₂ op Q (missing p tries k frame) ≤ 1 / 2^129 := by
  refine (missing_bound_128 p tries k frame A op hop inv Q hq odd width hk).trans ?_
  have h : ((Q+1 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  calc
    _ ≤ ((2 : ℝ)^64 / 2^128)^2 / 2 := by gcongr
    _ = _ := by norm_num

/-- On the unit branch the failure event uses the executable extractor. -/
theorem solver_bound_128 (hq : Nat.Prime q) (odd : 2 < q)
    (width : 2^p.tail ≤ 256) (hk : 264 ≤ k) :
    A.probability₂ op Q (solverFailure p tries k frame) ≤ (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  refine le_trans ?_ (missing_bound_128 p tries k frame A op hop inv Q hq odd width hk)
  apply A.probability₂_mono
  intro w H G h
  exact ⟨h.1,no_witness_of_failed p _ k (frame w) hq odd G h.1 h.2⟩

/-- The 128-bit curve pays only for the terminal term. The earlier
algebraic budget and commitment ambiguity remain explicit. -/
theorem repeated_successor_bound (hq : Nat.Prime q) (odd : 2 < q)
    (width : 2^p.tail ≤ 256) (hk : 264 ≤ k) (x₀ : Tagged.Key p tries) :
    A.probability₂ op Q (failedSuccessor p tries k frame) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 + A.probability₂ op Q (conflict p tries k frame) +
      Tagged.algebraicError p Q := by
  rw [add_assoc]
  refine le_trans (A.probability₂_split op Q _ (missing p tries k frame)
    (fun w H G => conflict p tries k frame w H G ∨ missedComparison p tries k frame w H G)
    (split_packet p tries k frame)) ?_
  apply add_le_add (missing_bound_128 p tries k frame A op hop inv Q hq odd width hk)
  exact (A.probability₂_split op Q _ _ _ (fun _ _ _ h => h)).trans (add_le_add le_rfl
    (comparison_bound p tries k frame A op hop Q hq x₀))

end Cryptix.CertiAkita.TerminalBatch
