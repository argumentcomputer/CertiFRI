import CryptixProofs.CertiAkita.AirAdaptive
import CryptixProofs.CertiAkita.AirBudget
import Mathlib.Data.Fintype.Sum

/-!
# Sequential AIR and opening verification with a single query register

A superposition query may span the AIR and opening domains. The opening
verifier starts only on the actual request returned by the prefix. The
tagged key type requires disjoint transcripts in a concrete instantiation.
No independence of the prover output and either subtranscript is used.
-/

namespace Cryptix.CertiAkita.OuterAir.Sequence

open Fp128 OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)

abbrev Comp (X α : Type) := OracleComp (fun _ : X => Digest64) α
abbrev Domain (n : ℕ) (X : Type) := Key n ⊕ X
abbrev Tape (n : ℕ) (X : Type) := Domain n X → Digest64
abbrev Backend (X : Type) := Commitment → Request → ByteArray → Comp X Bool

variable {X Y α : Type} {n : ℕ}

/-- Reindex a verifier program without simulating extra queries. -/
def move (f : X → Y) : Comp X α → Comp Y α
  | .pure a => .pure a
  | .queryBind k next => .queryBind (f k) fun d => move f (next d)

theorem move_run (H : Y → Digest64) (f : X → Y) (c : Comp X α) :
    (move f c).run H = c.run (H ∘ f) := by
  induction c with
  | pure => rfl
  | queryBind k next ih => rw [move, OracleComp.run_queryBind, ih]; rfl

theorem move_cost (f : X → Y) (c : Comp X α) {v : ℕ}
    (cost : c.QueryBound v) : (move f c).QueryBound v := by
  induction c generalizing v with
  | pure => exact OracleComp.queryBound_pure _ _
  | queryBind k next ih =>
    cases v with
    | zero => exact False.elim cost
    | succ v => exact fun d => ih d (cost d)

theorem move_trace (H : Y → Digest64) (f : X → Y) (c : Comp X α) :
    trace H (move f c) = (trace (H ∘ f) c).map fun z => (f z.1,z.2) := by
  induction c with
  | pure => rfl
  | queryBind k next ih => simp only [move, trace, ih, List.map_cons, Function.comp_apply]

structure Frame where
  ctx : Context
  cm : Commitment
  pre : ByteArray
  opening : ByteArray

variable (B : Backend X) (f : Frame)

/-- The opening verifier receives the same commitment, exact derived
request and measured opening bytes. Rejection in the prefix is final. -/
def program (n : ℕ) : Comp (Domain n X) Bool :=
  (move Sum.inl (OuterAir.program n f.ctx f.cm f.pre)).bind fun r =>
    match r with
    | none => .pure false
    | some req => move Sum.inr (B f.cm req f.opening)

def check (G : X → Digest64) : Check := fun cm r b => (B cm r b).run G

def accepts (H : Tape n X) :=
  verifyWith (H ∘ Sum.inl) f.ctx f.cm f.pre f.opening (check B (H ∘ Sum.inr))

theorem program_run (H : Tape n X) :
    (program B f n).run H = accepts B f H := by
  rw [program, OracleComp.run_bind, move_run, OuterAir.program_run, accepts, verifyWith]
  cases requestWith (H ∘ Sum.inl) f.ctx f.cm f.pre with
  | none => rfl
  | some req => exact move_run H Sum.inr _

theorem program_cost {baseRate : ℕ} (p : AirBudget n baseRate)
    (h : ∀ cm r b, (B cm r b).QueryBound p.openingQueries) :
    (program B f n).QueryBound p.verifier := by
  apply OracleComp.QueryBound.bind (move_cost _ _ (OuterAir.program_cost ..))
  rintro (_|req)
  · exact OracleComp.queryBound_pure _ _
  · exact move_cost _ _ (h ..)

theorem program_trace (H : Tape n X) :
    trace H (program B f n) =
      (trace (H ∘ Sum.inl) (OuterAir.program n f.ctx f.cm f.pre)).map
        (fun z => (Sum.inl z.1,z.2)) ++
      match requestWith (H ∘ Sum.inl) f.ctx f.cm f.pre with
      | none => []
      | some req => (trace (H ∘ Sum.inr) (B f.cm req f.opening)).map
          (fun z => (Sum.inr z.1,z.2)) := by
  rw [program, OracleReplay.trace_bind, move_trace, move_run, OuterAir.program_run]
  cases requestWith (H ∘ Sum.inl) f.ctx f.cm f.pre with
  | none => rfl
  | some req => exact congrArg (_ ++ ·) (move_trace H Sum.inr _)

end Cryptix.CertiAkita.OuterAir.Sequence
