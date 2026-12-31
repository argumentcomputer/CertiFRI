import CryptixProofs.CertiAkita.V7PcsStepRows

/-!
# The three deterministic PCS alternatives after local row agreement

Either the sampled tensor makes every reduced word close, a first
arity-dependent folding challenge loses the failure invariant, or
all actual indices land in the strict small set of accepting points.
The last alternative is a cardinality claim for this fixed run only.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PcsStep

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open Oracle Oracle.MerkleRO PcsRbr
open scoped Classical

namespace Run

variable (u : Run) (com : Rows)

theorem query (inputs : ¬u.InputFault com) (fri : ¬u.FriFault com)
    (last : u.Final) (t : Fin u.P.queries) (range : u.idx t < 2 ^ u.P.n) :
    QueryAcceptsMulti u.P.ldt (u.input com) (u.word com) u.β (u.point t) := by
  have atLevel (i : ℕ) (hi : i ≤ u.P.rounds) :
      u.point t ^ 2 ^ u.P.ldt.cumLog i =
        pointOfIndex u.P.ω u.P.n (u.P.n - u.P.cum i) (u.idx t >>> u.P.cum i) := by
    rw [point,u.P.ldt_cumLog hi]
    exact pointOfIndex_pow_two_pow u.P.prim le_rfl (u.P.cum_le_n i) _
  have current (i : ℕ) (hi : i ≤ u.P.rounds) :
      u.word com i (u.point t ^ 2 ^ u.P.ldt.cumLog i) =
        u.P.foldedTensor u.W u.M u.coord u.pf (u.msg 0) u.r u.β (u.idx t) t i := by
    rw [atLevel i hi]
    rcases lt_or_eq_of_le hi with h | rfl
    · exact (u.round com fri range h).1
    · rw [word,u.P.read_word_last,last t,Compiled.hornerEval_eq_eval,
        show u.P.cum u.P.rounds = u.P.arities.sum from cumLogArity_length _]
      rfl
  constructor
  · have eq := current 0 (Nat.zero_le _)
    have start := atLevel 0 (Nat.zero_le _)
    rw [MultiLdtInstance.cumLog_zero,pow_zero,pow_one] at eq start
    rw [eq,start,u.reduced com inputs range (Nat.zero_le _),u.P.foldedTensor_zero]
  · intro i hi
    rw [current (i+1) hi,atLevel (i+1) hi,atLevel i hi.le,u.P.ldt_logArity,
      (u.round com fri range hi).2,u.reduced com inputs range hi,u.P.foldedTensor_succ]
    rfl

variable (θ : ℝ)

def BadClaims := ClaimsFailMulti u.P.ldt u.P.shift θ (u.P.claims (u.msg 0) com)

def TensorMiss :=
  ∀ j ≤ u.P.rounds, CloseToCode (u.P.ldt.domain j) (u.P.ldt.degree j) θ (u.input com j)

def pending (k : ℕ) := u.P.ldt.Doomed θ (u.input com) (u.word com) u.β k

def FoldMiss :=
  ∃ k < u.P.rounds, u.pending com θ k ∧ ¬u.pending com θ (k+1)

/-- The accepting set does not consult the sampled indices or the
opening paths. It uses the full input and FRI words from `com`. -/
def accepting :=
  (u.P.ldt.domain 0).filter (QueryAcceptsMulti u.P.ldt (u.input com) (u.word com) u.β)

def QueryMiss :=
  u.pending com θ u.P.rounds ∧
    ((u.accepting com).card : ℝ) < θ * (u.P.ldt.domain 0).card ∧
    ∀ t, u.point t ∈ u.accepting com

def Residual :=
  u.BadClaims com θ ∧ (u.InputFault com ∨ u.FriFault com ∨
    u.TensorMiss com θ ∨ u.FoldMiss com θ ∨ u.QueryMiss com θ)

theorem split (bad : u.BadClaims com θ) (last : u.Final) (range : ∀ t, u.idx t < 2^u.P.n) :
    u.Residual com θ := by
  refine ⟨bad,?_⟩
  by_cases inputs : u.InputFault com
  · exact .inl inputs
  right
  by_cases fri : u.FriFault com
  · exact .inl fri
  right
  by_cases close : u.TensorMiss com θ
  · exact .inl close
  right
  by_cases loss : u.FoldMiss com θ
  · exact .inl loss
  right
  have all : ∀ i ≤ u.P.rounds, u.pending com θ i := by
    intro i hi
    induction i with
    | zero =>
      apply (u.P.ldt.doomed_zero_iff ..).mpr
      unfold TensorMiss at close
      push Not at close
      exact close
    | succ i ih =>
      by_contra lost
      exact loss ⟨i,hi,ih (Nat.le_of_succ_le hi),lost⟩
  have finish := all u.P.rounds le_rfl
  refine ⟨finish,u.P.ldt.card_accepting_lt _ _ _ (u.codeword com) finish.2 finish.1,?_⟩
  intro t
  exact Finset.mem_filter.mpr ⟨pointOfIndex_mem_twoAdicDomain' u.P.prim (Nat.zero_le _) _,
    u.query com inputs fri last t (range t)⟩

end Run

end Cryptix.CertiAkita.V7.PcsStep
