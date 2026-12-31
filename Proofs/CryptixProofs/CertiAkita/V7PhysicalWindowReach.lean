import CryptixProofs.CertiAkita.V7PhysicalWindowReplay

/-!
# A global no-abort invariant for the physical batch challenger

Reachability allows arbitrary observations, field draws and bit draws
from the seed. This covers adaptive choices and reuse of past states.
An invalid reachable state implies at least one failed window in the
same table, independent of the length of the execution.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air

inductive Reachable (H : Hash) : State → Prop
  | seed (seed : ByteArray) : Reachable H ⟨(seedCall seed).run H,true⟩
  | observe {s : State} (old : Reachable H s) (o : Obs) :
      Reachable H ((challenger H).observe s o)
  | field {s : State} (old : Reachable H s) :
      Reachable H ((challenger H).sampleExt s).2
  | bits {s : State} (old : Reachable H s) (b : ℕ) :
      Reachable H ((challenger H).sampleBits s b).2

variable {H : Hash} {s : State}

theorem seed_buffered (H : Hash) (seed : ByteArray) : Buffered H ((seedCall seed).run H) := by
  intro _ live
  exact (Nat.not_lt_zero _ live).elim

theorem Buffered.observe (h : Buffered H s.inner) (o : Obs) :
    Buffered H ((challenger H).observe s o).inner := by
  rw [observe_eq]
  cases ok : s.ok with
  | false => simpa only [v7BatchChallenger,ok,Bool.not_false,ite_true] using h
  | true =>
    have empty : (v7BatchChallenger.observe s o).inner.outWords.size = 0 := by
      cases o <;> simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,ite_false] <;> rfl
    intro _ live
    rw [empty] at live
    exact (Nat.not_lt_zero _ live).elim

theorem Buffered.bits (h : Buffered H s.inner) (b : ℕ) :
    Buffered H ((challenger H).sampleBits s b).2.inner := by
  simp only [challenger]
  split
  · exact h
  · exact h.word

private theorem draw_state (r : V7Challenger × Option GoldilocksExt5) :
    (draw r).2.inner = r.1 := by rcases r with ⟨c,_|x⟩ <;> rfl

private theorem draw_ok (r : V7Challenger × Option GoldilocksExt5) :
    (draw r).2.ok = r.2.isSome := by rcases r with ⟨c,_|x⟩ <;> rfl

theorem Buffered.field (h : Buffered H s.inner) :
    Buffered H ((challenger H).sampleExt s).2.inner := by
  simp only [challenger]
  split
  · exact h
  · rw [draw_state]
    exact h.extension

theorem Reachable.buffered (run : Reachable H s) : Buffered H s.inner := by
  induction run with
  | seed seed => exact seed_buffered H seed
  | observe _ o ih => exact ih.observe o
  | field _ ih => exact ih.field
  | bits _ b ih => exact ih.bits b

theorem field_ok (h : Buffered H s.inner) (live : s.ok = true) (safe : ¬ Exhausted H) :
    ((challenger H).sampleExt s).2.ok = true := by
  simp only [challenger,live,Bool.not_true,Bool.false_eq_true,ite_false,draw_ok]
  exact Option.isSome_iff_exists.mpr (extension_live safe h)

theorem Reachable.ok (run : Reachable H s) (safe : ¬ Exhausted H) : s.ok = true := by
  induction run with
  | seed => rfl
  | observe _ o ih => rw [observe_eq,V7Duplex.observe_ok,ih]
  | field old ih => exact field_ok old.buffered ih safe
  | bits _ b ih => simp only [challenger,ih,Bool.not_true,Bool.false_eq_true,ite_false,low]

theorem Reachable.failure (run : Reachable H s) (dead : s.ok = false) : Exhausted H := by
  by_contra safe
  rw [run.ok safe] at dead
  contradiction

theorem Reachable.extension_live (run : Reachable H s) (safe : ¬ Exhausted H) :
    ∃ x, ((extensionCall s.inner).run H).2 = some x :=
  Physical.extension_live safe run.buffered

attribute [local irreducible] challenger

theorem Reachable.observeAll (run : Reachable H s) (os : List Obs) :
    Reachable H ((challenger H).observeAll s os) := by
  induction os generalizing s with
  | nil => exact run
  | cons o os ih => exact ih (run.observe o)

theorem reachable_initial (H : Hash) (seed : ByteArray) (vk : Digest64) :
    Reachable H (initial H seed vk) :=
  (Reachable.seed seed).observeAll (header vk)

theorem reachable_start (H : Hash) (sys : Sys) (vk : Digest64) :
    Reachable H (start H sys vk) := reachable_initial ..

theorem Reachable.witness (run : Reachable H s) (b : ℕ) (w : Goldilocks) :
    Reachable H ((challenger H).checkWitness s b w).2 := by
  unfold Challenger.checkWitness
  split_ifs
  · exact run
  · exact run
  · exact (run.observe (.base w)).bits b

theorem Reachable.fields (run : Reachable H s) (n : ℕ) :
    Reachable H (sampleExtMany (challenger H) n s).2 := by
  induction n generalizing s with
  | zero => exact run
  | succ _ ih => exact ih run.field

theorem Reachable.tensor (run : Reachable H s) (W M : ℕ) :
    Reachable H (TensorSchedule.sample (challenger H) s W M).2 :=
  (run.fields (tensorNumChallenges W)).fields (tensorNumChallenges M)

theorem Reachable.commits (run : Reachable H s) (pow : ℕ) (roots : Array Digest64)
    (ws : Array Goldilocks) (n : ℕ) :
    Reachable H (commitPhase (challenger H) pow roots ws n s).2.2 := by
  induction n with
  | zero => exact run
  | succ i ih => exact ((ih.observe (.digest (roots.getD i default))).witness pow (ws.getD i 0)).field

theorem Reachable.lookup (run : Reachable H s) :
    Reachable H (lookupChallenges (challenger H) s).2.2 := by
  let b := (challenger H).sampleExt s
  let g := (challenger H).sampleExt ((challenger H).observe b.2 (.ext b.1))
  exact (run.field.observe (.ext b.1)).field.observe (.ext g.1)

theorem Reachable.main (run : Reachable H s) {I C : Type}
    (π : Proof Goldilocks GoldilocksExt5 Digest64 I C) :
    Reachable H (mainChallenges (challenger H) s π).state :=
  ((run.observeAll (secondMessage π)).field.observe (.digest π.quotientCommit)).field

end Cryptix.CertiAkita.V7.Physical
