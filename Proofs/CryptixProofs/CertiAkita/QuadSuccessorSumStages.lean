import CryptixProofs.CertiAkita.QuadSuccessorSumTrace

/-!
# Reducing the two parsed proofs to five witness claims

Work backwards from matching final claims to the products and
then the paired range test. In a clean trace this recovers all
five equalities on the original, unexpanded indexing domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

open OracleReplay (trace trace_bind)

variable {n : ℕ} {R : Register} {H : Hash} {h : Header} {raw : ByteArray}
    {off : ℕ} {s : Stage} {b : E} {c : Cursor} {last : Claims}

theorem finish_correct (t : Table n) (yes : finish raw off s b c = some last)
    (correct : Matching last.values t last.point) : Correct s t b c 0 := by
  unfold finish at yes
  obtain ⟨v,_,y⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨_,eq,done⟩ := Option.bind_eq_some_iff.mp y
  obtain rfl := Option.some.inj done
  have lastEq : c.claim = weight s.target c.point * mix b (applyGate s.phase v) := by
    unfold guard at eq
    split at eq
    · assumption
    · cases eq
  have image (j : Fin 5) : model (v j) = value t j (c.point.map model) := correct j
  simp only [Correct,cube,body,lastEq,QuadField.model_mul,model_weight,model_mix,model_gate,image]

theorem clean_stage (clean : Clean R H (stage h raw off s))
    (yes : (stage h raw off s).run H = some last)
    (correct : Matching last.values (grid R h.profile h.row s) last.point) :
    Matching s.initial (applyTable s.phase (grid R h.profile h.row s)) s.target := by
  unfold stage at clean yes
  obtain ⟨x,run,safe,absent⟩ := clean.probe yes
  rw [OracleComp.run_bind,OracleComp.run_pure] at run
  obtain ⟨cursor,stepsOk,lastEq⟩ := Option.bind_eq_some_iff.mp run
  have final := finish_correct (grid R h.profile h.row s) lastEq correct
  have start := clean_steps (c:=beginAt s x) (by simp [beginAt]) safe.bind.1 stepsOk final
  by_contra wrong
  exact absent ⟨wrong,start⟩

def Opened (a : Profile) (u : Array F) (claims : Claims) :=
  Matching claims.values (lanes a u) claims.point

theorem clean_verification {r : Request} (clean : Clean R H (verification r raw))
    (yes : (verification r raw).run H = some last)
    (opened : Opened r.header.profile (R r.header.profile r.header.row) last) :
    ZeroTest r.header.profile (R r.header.profile r.header.row) r.point := by
  unfold verification at clean yes
  split at yes
  · next h =>
    rw [ite_eq_left h] at clean
    rw [OracleComp.run_bind] at yes
    obtain ⟨left,right⟩ := clean.bind
    cases eq : (stage r.header raw 0 ⟨.range,r.point,fun _ => 0⟩).run H with
    | none => rw [eq] at yes;cases yes
    | some z =>
      rw [eq] at yes right
      have middle := clean_stage (s:=⟨.square,z.point,z.values⟩) right yes opened
      have root := clean_stage left eq middle
      exact zero_test _ _ _ (fun j => (root j).symm)
  · cases yes

def Failure (R : Register) (r : Request) (raw : ByteArray) (H : Hash) :=
  ∃ last, reduce (oracle H) r raw = some last ∧
    Opened r.header.profile (R r.header.profile r.header.row) last ∧
    ¬ ZeroTest r.header.profile (R r.header.profile r.header.row) r.point

theorem locate {r : Request} (wrong : Failure R r raw H) :
    ∃ z d, (z,d) ∈ trace H (verification r raw) ∧ bad R z d := by
  obtain ⟨last,yes,openings,fail⟩ := wrong
  rw [← run_verification] at yes
  by_contra none
  exact fail (clean_verification (fun z d mem mark => none ⟨z,d,mem,mark⟩) yes openings)

set_option exponentiation.threshold 512

def price (Q : ℕ) : ℝ := 16*((Q+57 : ℕ) : ℝ)^2*(9/2^280) + 112/2^512

theorem fixed {W : Type} [Fintype W] (R : Register) (r : W → Request) (input : W → ByteArray)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w => Failure R (r w) (input w)) ≤ price Q := by
  have bound := Qrom.trace_bound (fun w => verification (r w) (input w)) (bad R) (rate R)
    (by positivity) C xor (QuadLane.addr default 0) Digest64.zero Qrom.xor_blank Q 56 _
    (fun _ => cost_verification ..) (fun _ _ => locate)
  rw [Qrom.digest_card] at bound
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*56 = 112 by norm_num] using bound

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
