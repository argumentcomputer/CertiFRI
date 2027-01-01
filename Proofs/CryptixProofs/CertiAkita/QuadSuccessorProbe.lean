import CryptixProofs.CertiAkita.QuadSuccessorProjection

/-!
# Sequential range probes

Each successful coordinate consumes one digest under the existing
quadratic field and 24-bit work rule. The key function can incorporate
per-step nonces. The proof charges any failure to tie the actual
visited addresses to fixed residual tables and exact prefixes separately.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Nibble

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space)
open LinkPath (Hash)
open Qrom (Prover xor probability)
open scoped Classical

structure View where
  n : ℕ
  e : Table n
  xs : List L

def Mark (t : View) (d : Digest64) : Prop :=
  t.xs.length < t.n ∧ Live t.e t.xs ∧
    ∃ x, QuadDraw.draw? d = some x ∧ ¬ Live t.e (t.xs ++ [model x])

set_option exponentiation.threshold 512

theorem rate (t : View) : FractionLE (Mark t) (1/2^280) := by
  by_cases start : t.xs.length < t.n ∧ Live t.e t.xs
  · obtain ⟨f,deg,ne,hit⟩ := restriction t.e t.xs start.1 start.2
    have sparse := QuadDraw.root_rate f 1 deg ne
    rw [Nat.cast_one] at sparse
    apply sparse.mono_left
    rintro d ⟨_,_,x,read,stop⟩
    exact ⟨x,read,hit _ stop⟩
  · apply (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1/2^280)).mono_left
    exact fun _ h => start ⟨h.1,h.2.1⟩

abbrev Address := List L → Space

def sample (key : Address) : ℕ → List L → OracleComp (fun _ : Space => Digest64) (Option (List L))
  | 0, xs => .pure (some xs)
  | k+1, xs => .queryBind (key xs) fun d =>
    match QuadDraw.draw? d with
    | none => .pure none
    | some x => sample key k (xs ++ [model x])

theorem cost (key : Address) (k : ℕ) (xs : List L) : (sample key k xs).QueryBound k := by
  induction k generalizing xs with
  | zero => trivial
  | succ k ih =>
    rw [sample]
    intro d
    dsimp only
    cases QuadDraw.draw? d with
    | none => trivial
    | some x => exact ih _

/-- Compare the book only at addresses actually visited by the sampler.
The prover can choose the key function through the measured output. -/
def Tracked (book : Space → View) (key : Address) (H : Hash) {n : ℕ} (e : Table n) :
    ℕ → List L → Prop
  | 0, _ => True
  | k+1, xs => book (key xs) = ⟨n,e,xs⟩ ∧
    match QuadDraw.draw? (H (key xs)) with
    | none => True
    | some x => Tracked book key H e k (xs ++ [model x])

theorem locate {n : ℕ} (key : Address) (H : Hash) (book : Space → View) (e : Table n)
    (k : ℕ) (xs ys : List L) (len : xs.length + k = n)
    (agree : Tracked book key H e k xs) (live : Live e xs)
    (run : (sample key k xs).run H = some ys) (zero : ∀ j, value e j ys = 0) :
    ∃ q d, (q,d) ∈ OracleReplay.trace H (sample key k xs) ∧ Mark (book q) d := by
  induction k generalizing xs with
  | zero =>
    obtain ⟨j,z,h,ne⟩ := live
    have empty : z = [] := List.eq_nil_of_length_eq_zero (by omega)
    have eq : xs = ys := Option.some.inj run
    rw [empty,List.append_nil,eq] at ne
    exact (ne (zero j)).elim
  | succ k ih =>
    rw [sample,OracleComp.run_queryBind] at run
    rw [Tracked] at agree
    rw [sample,OracleReplay.trace]
    cases h : QuadDraw.draw? (H (key xs)) with
    | none => rw [h] at run;cases run
    | some x =>
      simp only [h] at agree run ⊢
      by_cases remains : Live e (xs ++ [model x])
      · obtain ⟨q,d,mem,bad⟩ := ih _ (by simp;omega) agree.2 remains run
        exact ⟨q,d,List.mem_cons_of_mem _ mem,bad⟩
      · refine ⟨key xs,H (key xs),List.mem_cons_self,?_⟩
        rw [agree.1]
        exact ⟨by dsimp;omega,live,x,h,remains⟩

end Nibble
end Cryptix.CertiAkita.QuadSuccessor
