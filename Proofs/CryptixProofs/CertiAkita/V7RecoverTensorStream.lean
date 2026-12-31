import CryptixProofs.CertiAkita.V7LookupDrawRound
import CryptixProofs.CertiAkita.V7DuplexWindows

/-!
# Recover consecutive field draws solely from squeeze words

Use a reversible partition of the tape. Each field starts at the first
unread word and receives its full 320-word allocation by padding at the
far end. This preserves all rejection decisions and the exact residual
tape used by the next draw. No distributional assumption is required.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open HonestRunOracle
open V7Sample (Within)
open V7Duplex.Pack (cut cut_done collect resize)

variable {α : Type} {n : ℕ} {r : Rd (Option α)} {H : Hash} {s : State}

private theorem cut_read (H : Hash) (m n : ℕ) (k : UInt64 → Rd (Option α))
    (c : V7Challenger) :
    cut m (n+1) (.read k) (Physical.input H (m+(n+1)) c) =
      let v := (Physical.word c).run H
      let t := cut m n (k v.2) (Physical.input H (m+n) v.1)
      (Fin.cons v.2 t.1,t.2) := rfl

/-- This works for arbitrary oracle replies, including a partial buffer
at the start and exhaustion of any coordinate. -/
theorem cut_eq (H : Hash) (m : ℕ) (bound : Within n r) (c : V7Challenger) :
    let t := cut m n r (Physical.input H (m+n) c)
    let actual := (Physical.scan r c).run H
    V7Sample.sample r t.1 = actual.2 ∧ t.2 = Physical.input H m actual.1 := by
  induction bound generalizing c with
  | done a =>
    rw [cut_done,Physical.scan,run_pure]
    refine ⟨?_,rfl⟩
    unfold V7Sample.sample
    cases List.ofFn _ <;> rfl
  | read k ih =>
    rw [cut_read,Physical.scan,run_bind]
    dsimp only
    rw [V7Sample.sample,List.ofFn_cons,feed]
    exact ih _ _

def fields (m n : ℕ) (t : V7Sample.Tape (m+320*n)) :
    Option (List GoldilocksExt5) × V7Sample.Tape m :=
  let p := collect m n n t
  ((List.ofFn p.1).mapM (V7Sample.ext 64),p.2)

private theorem one (safe : ¬ Aborted H) (run : Reachable H s) (m : ℕ) :
    let t := cut m 320 (V7Sample.extension 64) (Physical.input H (m+320) s.inner)
    let p := (Physical.challenger H).sampleExt s
    V7Sample.ext 64 t.1 = some p.1 ∧ t.2 = Physical.input H m p.2.inner := by
  have exactRead := cut_eq H m (V7Sample.extension_bound 64) s.inner
  change V7Sample.ext 64 _ = ((Physical.extensionCall s.inner).run H).2 ∧
    _ = Physical.input H m ((Physical.extensionCall s.inner).run H).1 at exactRead
  have good := LookupDraw.live safe run.field
  simp only [Physical.challenger,LookupDraw.live safe run,Bool.not_true,Bool.false_eq_true,
    ite_false] at good ⊢
  generalize (Physical.extensionCall s.inner).run H = q at *
  rcases q with ⟨c,_|a⟩
  · contradiction
  · exact exactRead

private theorem resized {k l : ℕ} (e : k = l) (c : V7Challenger) :
    resize e (Physical.input H k c) = Physical.input H l c := rfl

private theorem part (safe : ¬ Aborted H) (run : Reachable H s) (m n : ℕ) :
    let t := collect m (n+1) (n+1) (Physical.input H (m+320*(n+1)) s.inner)
    let pair := (Physical.challenger H).sampleExt s
    let rest := collect m n n (Physical.input H (m+320*n) pair.2.inner)
    V7Sample.ext 64 (t.1 0) = some pair.1 ∧ Fin.tail t.1 = rest.1 ∧ t.2 = rest.2 := by
  have h := one safe run (m+320*n)
  dsimp only at h
  rw [collect]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Equiv.trans_apply,
    Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply,Equiv.refl_apply,Fin.consEquiv_apply,
    Prod.map,Fin.tail_cons,Fin.cons_zero,resized,h.1,h.2,and_self]

/-- The second component is the stream after the physical draw. In
particular the two tensor vectors may straddle one squeeze block. -/
theorem fields_eq (safe : ¬ Aborted H) (run : Reachable H s) (m n : ℕ) :
    let p := sampleExtMany (Physical.challenger H) n s
    fields m n (Physical.input H (m+320*n) s.inner) =
      (some p.1,Physical.input H m p.2.inner) := by
  induction n generalizing s with
  | zero =>
    simp only [fields,List.ofFn_zero,List.mapM_nil]
    rfl
  | succ n ih =>
    obtain ⟨head,tail,post⟩ := part safe run m n
    have later := ih run.field
    dsimp only [fields] at later
    obtain ⟨read,step⟩ := Prod.mk.inj later
    rw [fields]
    dsimp only
    rw [List.ofFn_succ,List.mapM_cons,head]
    change (Fin.tail _) = _ at tail
    unfold Fin.tail at tail
    rw [tail,read,post,step]
    rfl

end Cryptix.CertiAkita.V7.RecoverTensor
