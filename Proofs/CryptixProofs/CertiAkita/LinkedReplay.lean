import CryptixProofs.CertiAkita.LinkedPathBound

/-!
# Recording a full adaptive chain after measurement

The measured output selects the message functions. Each function can
use the preceding digest, but must copy that digest into its input. One
vector query per absorption and one for the last stream suffice. The
test sees the sequence of actual inputs in reverse temporal order.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Chain

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open scoped Classical

set_option exponentiation.threshold 512

variable {M : Type} {k : ℕ} (prev : M → Digest64)
  (n : ℕ) (test : List M → Row k → Prop)

abbrev Steps (M : Type) := List (Digest64 → M)

def copied (st : Steps M) := ∀ f ∈ st, ∀ d, prev (f d) = d

def book (F : Oracle M k) :
    Steps M → List M → Digest64 → List M × Digest64
  | [],ms,d => (ms,d)
  | f :: fs,ms,d => book F fs (f d :: ms) (F (.inl (f d)))

def check : Steps M → Digest64 → Program M k Unit
  | [],d => .queryBind (last d) fun _ => .pure ()
  | f :: fs,d => .queryBind (.inl (f d)) fun v => check fs (v 0)

theorem budget (fs : Steps M) (d : Digest64) :
    (check (k := k) fs d).QueryBound (fs.length+1) := by
  induction fs generalizing d with
  | nil => exact fun _ => OracleComp.queryBound_pure ..
  | cons f fs ih => exact fun v => ih (v 0)

theorem history (fs : Steps M) (layout : copied prev fs) (T : Key M → Row k)
    (D : DB M k) (ms : List M) (d : Digest64) (old : path prev D ms d)
    (seen : ∀ x y, (x,y) ∈ OracleReplay.trace T (check fs d) → D x = some y) :
    let p := book (scalar T) fs ms d
    path prev D p.1 p.2 ∧ p.1.length = fs.length + ms.length ∧
      D (last p.2) = some (T (last p.2)) := by
  induction fs generalizing ms d with
  | nil => exact ⟨old,(Nat.zero_add _).symm,seen _ _ (List.mem_cons_self ..)⟩
  | cons f fs ih =>
    have now : path prev D (f d :: ms) (T (.inl (f d)) 0) :=
      ⟨_,seen _ _ (List.mem_cons_self ..),rfl,by rw [layout f (List.mem_cons_self ..)]; exact old⟩
    have rest : copied prev fs :=
      fun g h x => layout g (List.mem_cons_of_mem _ h) x
    have line := ih rest _ _ now (fun x y h => seen x y (List.mem_cons_of_mem _ h))
    dsimp only at line ⊢
    rw [book,List.length_cons,Nat.succ_add]
    exact line

variable {W : Type} (fs : W → Steps M) (initial : Digest64)

def hit (w : W) (F : Oracle M k) :=
  let p := book F (fs w) [] initial
  test p.1 (fun i => F (.inr (((),p.2),i)))

theorem records (layout : ∀ w, copied prev (fs w)) (size : ∀ w, (fs w).length = n) :
    witnesses (fun w => check (fs w) initial)
      (fun w T => hit test fs initial w (scalar T)) (bad prev n test) := by
  intro w T ok D seen
  obtain ⟨line,len,lastHit⟩ := history prev (fs w) (layout w) T D [] initial trivial seen
  rw [size,List.length_nil,Nat.add_zero] at len
  exact .inr ⟨_,_,_,len,line,lastHit,ok⟩

theorem estimate [Fintype M] [DecidableEq M] [Fintype W]
    (A : Prover (Address M k) Digest64 W) (Q : ℕ) {ε : ℝ}
    (positive : 0 ≤ ε) (rare : ∀ ms, ms.length = n → FractionLE (test ms) ε)
    (layout : ∀ w, copied prev (fs w)) (size : ∀ w, (fs w).length = n) :
    probability A xor Q (hit test fs initial) ≤ price Q (n+1) ε :=
  bound prev n test (fun w => check (fs w) initial) (hit test fs initial) A Q _ positive rare
    (fun w => (size w) ▸ budget (fs w) initial) (records prev n test fs initial layout size)

end Cryptix.CertiAkita.Qrom.Chain
