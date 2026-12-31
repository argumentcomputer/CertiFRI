import CryptixProofs.CertiAkita.AirSequence

/-!
# Processing each reply in an adaptive verifier program

A key-dependent, deterministic transformation is applied before the
continuation observes its answer. The original trace is recovered by
transforming the replies in order. Keys, repeated queries and branch
selection all refer to the actual filtered execution.
-/

namespace Cryptix.CertiAkita.OuterAir.Sequence

open Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)

variable {X α : Type}

def reanswer (gate : X → Digest64 → Digest64) : Comp X α → Comp X α
  | .pure a => .pure a
  | .queryBind k next => .queryBind k fun d => reanswer gate (next (gate k d))

theorem reanswer_run (H : X → Digest64) (gate : X → Digest64 → Digest64) (c : Comp X α) :
    (reanswer gate c).run H = c.run (fun k => gate k (H k)) := by
  induction c with
  | pure => rfl
  | queryBind k next ih => rw [reanswer, OracleComp.run_queryBind, ih]; rfl

theorem reanswer_cost (gate : X → Digest64 → Digest64) (c : Comp X α) {v : ℕ}
    (h : c.QueryBound v) : (reanswer gate c).QueryBound v := by
  induction c generalizing v with
  | pure => exact OracleComp.queryBound_pure _ _
  | queryBind k next ih =>
    cases v with
    | zero => exact False.elim h
    | succ v => exact fun d => ih (gate k d) (h (gate k d))

theorem reanswer_trace (H : X → Digest64) (gate : X → Digest64 → Digest64) (c : Comp X α) :
    trace (fun k => gate k (H k)) c =
      (trace H (reanswer gate c)).map fun z => (z.1,gate z.1 z.2) := by
  induction c with
  | pure => rfl
  | queryBind k next ih => simp only [reanswer, trace, ih, List.map_cons]

theorem reanswer_mem (H : X → Digest64) (gate : X → Digest64 → Digest64) (c : Comp X α)
    {k : X} {d : Digest64} (mem : (k,d) ∈ trace (fun k => gate k (H k)) c) :
    ∃ y, (k,y) ∈ trace H (reanswer gate c) ∧ gate k y = d := by
  rw [reanswer_trace] at mem
  obtain ⟨⟨u,y⟩,hit,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨y,hit,rfl⟩

end Cryptix.CertiAkita.OuterAir.Sequence
