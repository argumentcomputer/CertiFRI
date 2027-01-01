import CryptixProofs.CertiAkita.DirectPairReportList
import CryptixProofs.CertiAkita.DirectPairCandidate

/-!
# Evidence lists from the actual pair comparator

Construct each list directly from the selected input, the shared
setup and the two observations recovered by the comparator. A
failed decode produces the empty list. The size bound counts
candidate reports, not the time to compute or verify each report.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F K L)
open Reduction (Header)
open DigitCheck (shape Ranged)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadProduct (encodeRow encodeRow_size)
open QuadSuccessor (Columns RowConflict)
open Fold

open DigitCheck (Edge Shape)
open ExtractRegistry (blocks positions)

open TraceLine (Hash)
open Cryptix.CertiFRI.Oracle (OracleComp)

def outputs (x : Input) (s : Array F) : Option Candidate → List Output
  | none => []
  | some (.digit e u v) => digitOutputs (shape e x.profile) s u v 8
  | some (.source h k cells u cells' u') => initialOutputs x s h k cells u cells' u'
  | some (.child h k u v u' v') => childOutputs x s h k u v u' v'

theorem outputs_score {x : Input} {s : Array F} {c : Option Candidate}
    (pin : QuadSetup.derive? x.profile.capacity = some s) (ok : accepts x s c) :
    ∃ out ∈ outputs x s c, Score s 8 out := by
  cases c with
  | none => exact False.elim ok
  | some c =>
    cases c with
    | digit e u v =>
      exact digit_wins (shape e x.profile) s u v (profile_pin (a:=x.profile) pin) ok
    | source h k cells u cells' u' => exact initial_wins ok.2
    | child h k u v u' v' => exact child_wins ok.2

def count (a : Profile) : Job → ℕ
  | .digit e => blocks (shape e a) + 3
  | .signed .first => a.width + 8
  | .signed .second => blocks (shape .first a) + 7

theorem counts (a : Profile) :
    count a (.digit .first) ≤ 259 ∧ count a (.digit .second) ≤ 131 ∧
    count a (.signed .first) ≤ 1032 ∧ count a (.signed .second) ≤ 263 := by
  cases a <;> decide +kernel

theorem count_le (a : Profile) (j : Job) : count a j ≤ 1032 := by
  obtain ⟨h,k,l,r⟩ := counts a
  rcases j with (_|_)|(_|_) <;> omega

theorem outputs_length (x : Input) (s : Array F) (c : Option Candidate) :
    (outputs x s c).length ≤ 1032 := by
  rcases c with _|c
  · exact Nat.zero_le _
  cases c with
  | digit e u v => rw [outputs,digit_length]; exact count_le x.profile (.digit e)
  | source h k cells u cells' u' =>
    rw [outputs,initial_length]
    exact count_le x.profile (.signed .first)
  | child h k u v u' v' =>
    rw [outputs,child_length]
    exact count_le x.profile (.signed .second)

theorem outputs_per_job (x : Input) (s : Array F) (front : Front)
    (a b : Observation) (j : Job) (H : Hash) :
    (outputs x s ((compare front a b j).run H)).length ≤ count x.profile j := by
  rcases j with e|e
  · rw [compare,OracleComp.run_pure,outputs,digit_length]
    exact le_rfl
  cases e with
  | first =>
    rw [compare,OracleComp.run_pure,source?]
    cases head? front a.packet <;> cases head? front b.packet <;>
      simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some,Option.pure_def,
        outputs,List.length_nil,Nat.zero_le,initial_length,count,le_refl]
  | second =>
    rw [compare,child_run]
    cases Sequential.middle (frozen front H) a.packet H <;>
      cases Sequential.middle (frozen front H) b.packet H <;>
      simp only [Option.bind_none,Option.bind_some,outputs,List.length_nil,
        Nat.zero_le,child_length,count,le_refl]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
