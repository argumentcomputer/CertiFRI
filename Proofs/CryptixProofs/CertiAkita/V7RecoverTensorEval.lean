import CryptixProofs.CertiAkita.V7RecoverTensor

/-!
# Sequential evaluation of the round-six projection

The reversible partition is convenient for finite counting. For
execution only the current word position is needed. This reader
never constructs unused words. Its equality with the partition is
unconditional, including rejection cases and empty schedules.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open HonestRunOracle
open V7Duplex.Pack (cut cut_done collect resize)

def segment (u : ℕ → UInt64) (i n : ℕ) : V7Sample.Tape n := fun j => u (i+j.val)

def inspect {α : Type} (u : ℕ → UInt64) : Rd (Option α) → ℕ → Option α × ℕ
  | .done v,i => (v,i)
  | .read k,i => inspect u (k (u i)) (i+1)
  | .absorb _ _,i => (none,i)

private theorem step_cut {α : Type} (m n : ℕ) (k : UInt64 → Rd (Option α))
    (u : ℕ → UInt64) (i : ℕ) :
    cut m (n+1) (.read k) (segment u i (m+(n+1))) =
      let t := cut m n (k (u i)) (segment u (i+1) (m+n))
      (Fin.cons (u i) t.1,t.2) := by
  have tail : Fin.tail (segment u i (m+n+1)) = segment u (i+1) (m+n) := by
    funext j
    change u (i+(j.val+1)) = u (i+1+j.val)
    rw [show i+(j.val+1) = i+1+j.val by omega]
  have head : segment u i (m+n+1) 0 = u i := rfl
  have cons (t : V7Sample.Tape (m+n+1)) :
      cut m (n+1) (.read k) t =
        let r := cut m n (k (t 0)) (Fin.tail t)
        (Fin.cons (t 0) r.1,r.2) := rfl
  exact (cons (segment u i (m+n+1))).trans (by simp only [head,tail])

theorem cut_segment {α : Type} {n : ℕ} {r : Rd (Option α)}
    (bound : V7Sample.Within n r) (m : ℕ) (u : ℕ → UInt64) (i : ℕ) :
    let t := cut m n r (segment u i (m+n))
    let answer := inspect u r i
    V7Sample.sample r t.1 = answer.1 ∧ t.2 = segment u answer.2 m := by
  induction bound generalizing i with
  | done a =>
    rw [cut_done]
    refine ⟨?_,rfl⟩
    unfold V7Sample.sample
    cases List.ofFn _ <;> rfl
  | read k ih =>
    rw [step_cut,inspect]
    dsimp only
    rw [V7Sample.sample,List.ofFn_cons,feed]
    exact ih _ _

def scan (u : ℕ → UInt64) : ℕ → ℕ → Option (List GoldilocksExt5) × ℕ
  | 0,i => (some [],i)
  | n+1,i =>
    let p := inspect u (V7Sample.extension 64) i
    let q := scan u n p.2
    ((do let x ← p.1; let xs ← q.1; return x :: xs), q.2)

private theorem resize_segment {k l : ℕ} (e : k = l) (u : ℕ → UInt64) (i : ℕ) :
    resize e (segment u i k) = segment u i l := rfl

private theorem step_segment (m n : ℕ) (u : ℕ → UInt64) (i : ℕ) :
    let t := collect m (n+1) (n+1) (segment u i (m+320*(n+1)))
    let p := inspect u (V7Sample.extension 64) i
    let next := collect m n n (segment u p.2 (m+320*n))
    V7Sample.ext 64 (t.1 0) = p.1 ∧ Fin.tail t.1 = next.1 ∧ t.2 = next.2 := by
  have h := cut_segment (V7Sample.extension_bound 64) (m+320*n) u i
  dsimp only at h
  rw [collect]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Equiv.trans_apply,
    Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply,Equiv.refl_apply,Fin.consEquiv_apply,
    Prod.map,Fin.tail_cons,Fin.cons_zero,resize_segment,V7Sample.ext,h.1,h.2,and_self]

theorem fields_segment (m n : ℕ) (u : ℕ → UInt64) (i : ℕ) :
    fields m n (segment u i (m+320*n)) =
      ((scan u n i).1,segment u (scan u n i).2 m) := by
  induction n generalizing i with
  | zero =>
    simp only [fields,List.ofFn_zero,List.mapM_nil]
    rfl
  | succ n ih =>
    obtain ⟨head,tail,post⟩ := step_segment m n u i
    unfold Fin.tail at tail
    have later := ih (inspect u (V7Sample.extension 64) i).2
    dsimp only [fields] at later
    obtain ⟨read,more⟩ := Prod.mk.inj later
    dsimp only [fields]
    rw [List.ofFn_succ,List.mapM_cons,head,tail,read,post,more,scan]

def evaluate? (p : FriParams) (shape : ClaimShape) (v : Stream) :
    Option (TensorSchedule GoldilocksExt5) := do
  let W := maxWidth shape
  let M := maxOpeningsPerHeight p.logBlowup shape
  let u := fun i : ℕ => (digest64Words (v (i/8).toUInt64)).getD (i%8) 0
  let first := scan u (tensorNumChallenges W) 0
  let col ← first.1
  let opn ← (scan u (tensorNumChallenges M) first.2).1
  return ⟨col.toArray,opn.toArray,tensorWeights col.toArray W,tensorWeights opn.toArray M⟩

theorem evaluate_eq (p : FriParams) (shape : ClaimShape) (v : Stream) :
    evaluate? p shape v = project? p shape v := by
  let u := fun i : ℕ => (digest64Words (v (i/8).toUInt64)).getD (i%8) 0
  have split (n : ℕ) : tape v n = segment u 0 n := by
    funext i
    rw [tape,segment,Nat.zero_add]
  simp only [project?,split,fields_segment]
  rfl

end Cryptix.CertiAkita.V7.RecoverTensor
