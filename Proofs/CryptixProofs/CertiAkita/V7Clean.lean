import CryptixProofs.CertiAkita.V7Sponge
import CryptixProofs.CertiAkita.OracleReplayTrace

/-!
# Logical outcomes backed by the actual compiled v7 query trace

A covered accepting execution has no out-of-domain lookups. Each entry
in its logical outcome log therefore has a concrete query and answer in
the ordered compiled trace. Repeated keys can reuse the earlier answer.
The congruence argument needs no agreement away from the observed keys.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Sponge

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 OracleComp

open scoped Classical

private theorem record {D : Type} [DecidableEq D] {T : D → Type}
    (f : ∀ q, T q) (P : D → Prop) (l : Log T) (q : D)
    (old : ∀ k a, l.dlookup k = some a → f k = a ∧ P k) (hq : P q) :
    ∃ l', Outcome (query q) l (f q) l' ∧ ∀ k a, l'.dlookup k = some a → f k = a ∧ P k := by
  cases lookup : l.dlookup q with
  | some v =>
    have hv := (old _ _ lookup).1
    exact ⟨l, outcome_query.mpr (.inl ⟨hv.symm ▸ lookup, rfl⟩), old⟩
  | none =>
    refine ⟨_, outcome_query.mpr (.inr ⟨lookup, rfl⟩), ?_⟩
    intro k a entry
    rw [List.dlookup_append] at entry
    cases previous : l.dlookup k with
    | some b =>
      rw [previous, Option.some_or, Option.some.injEq] at entry
      exact entry ▸ old _ _ previous
    | none =>
      rw [previous, Option.none_or] at entry
      by_cases he : k = q
      · subst k
        rw [List.dlookup_cons_eq, Option.some.injEq] at entry
        exact ⟨entry, hq⟩
      · rw [List.dlookup_cons_ne _ _ he] at entry
        contradiction

section Trace

variable {F E D K U V α : Type} [Field K] [Inhabited D]
  [DecidableEq F] [DecidableEq E] [DecidableEq K] [DecidableEq D]
  {nr ns w : ℕ}
  (br : SpongeDbBridge F E D K nr ns w U V)
  (enc : SpongeQuery (SpongeStarkMsg F E D) D (HashQuery K D) → Option U)
  (H : U → V)

private theorem compiled_aux (need : U → Prop)
    (c : OracleComp (STAnsSponge F E D K nr ns w) α)
    (dom : CompInDomain enc c (br.oracleOf enc H))
    (seen : ∀ x, (x,H x) ∈ OracleReplay.trace H (br.compileComp enc c) → need x)
    (l : Log (STAnsSponge F E D K nr ns w))
    (old : ∀ q a, l.dlookup q = some a → br.oracleOf enc H q = a ∧ ∃ x, enc q = some x ∧ need x) :
    ∃ l', Outcome c l (c.run (br.oracleOf enc H)) l' ∧
      ∀ q a, l'.dlookup q = some a → br.oracleOf enc H q = a ∧ ∃ x, enc q = some x ∧ need x := by
  induction c generalizing l with
  | pure a => exact ⟨l, ⟨rfl,rfl⟩, old⟩
  | queryBind q k ih =>
    obtain ⟨here, rest⟩ := dom
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp here
    have ans : br.ansOf x (H x) q = br.oracleOf enc H q := by
      simp only [SpongeDbBridge.oracleOf, hx]
    simp only [SpongeDbBridge.compileComp, hx, OracleReplay.trace, ans] at seen
    have needx := seen x (List.mem_cons_self ..)
    obtain ⟨mid, first, old'⟩ := record (br.oracleOf enc H)
      (fun t => ∃ u, enc t = some u ∧ need u) l q old ⟨x,hx,needx⟩
    obtain ⟨last, tail, good⟩ := ih (br.oracleOf enc H q) rest
      (fun u hm => seen u (List.mem_cons_of_mem _ hm)) mid old'
    exact ⟨last, outcome_queryBind.mpr ⟨_,mid,first,tail⟩, good⟩

/-- Every logical lookup from an initially empty log has a corresponding
concrete key on the actual run. A domain proof rules out silent defaults. -/
theorem compiled_outcome (c : OracleComp (STAnsSponge F E D K nr ns w) α)
    (dom : CompInDomain enc c (br.oracleOf enc H)) :
    ∃ l, Outcome c [] (c.run (br.oracleOf enc H)) l ∧
      ∀ q a, l.dlookup q = some a → br.oracleOf enc H q = a ∧
        ∃ x, enc q = some x ∧ (x,H x) ∈ OracleReplay.trace H (br.compileComp enc c) :=
  compiled_aux br enc H
    (fun x => (x,H x) ∈ OracleReplay.trace H (br.compileComp enc c)) c dom
    (fun _ mem => mem) [] (by simp)

end Trace

variable (sys : System5) (b : BatchBounds) (init : Digest64)

/-- The bounded logical lookup program for the given attempt. Its trace
provides the observed keys needed to transfer verifier acceptance. -/
def cleanProgram (a : Attempt) : OracleComp (fun _ : X sys b => Y sys) Bool :=
  (bridge sys b).compileComp (encode sys b) (batchComp init starkModel sys b.toBounds true a)

theorem cleanProgram_bound (a : Attempt) :
    (cleanProgram sys b init a).QueryBound (calls sys b) :=
  queryBound_compileComp (bridge sys b) (encode sys b)
    (queryBound_batchComp init starkModel sys b.toBounds true a)

variable {a : Attempt} {H G : X sys b → Y sys}

/-- Recover the exact logical outcome from the bounded compiled
program. Coverage and acceptance are for the original oracle alone. -/
theorem clean_outcome (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (covered : BatchCoveredPinned sys b.toBounds a)
    (accepted : batchPinnedPrunedSpongeAccepts init starkModel sys true (oracle sys b H) a = true) :
    let c := batchComp (fslots := 32) (slots := sys.fri.numQueries+1) (width := 32)
      init starkModel sys b.toBounds true a
    ∃ l, Outcome c [] (c.run (oracle sys b H)) l ∧
      ∀ q v, l.dlookup q = some v → oracle sys b H q = v ∧
        ∃ x, encode sys b q = some x ∧ (x,H x) ∈ OracleReplay.trace H (cleanProgram sys b init a) :=
  compiled_outcome (bridge sys b) (encode sys b) H _
    (compInDomain_batchComp_of_accepts init starkModel sys b.toBounds true
      (fun _ => cap) fixed (oracle sys b H) a accepted covered)

/-- Acceptance is unchanged if all observed answers are kept. The
verifier is free to choose each subsequent query from previous replies. -/
theorem accept_congr (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (covered : BatchCoveredPinned sys b.toBounds a)
    (accepted : batchPinnedPrunedSpongeAccepts init starkModel sys true (oracle sys b H) a = true)
    (agree : ∀ x y, (x,y) ∈ OracleReplay.trace H (cleanProgram sys b init a) → G x = y) :
    batchPinnedPrunedSpongeAccepts init starkModel sys true (oracle sys b G) a = true := by
  obtain ⟨l,run,lookups⟩ := clean_outcome sys b init cap fixed covered accepted
  refine batchPinnedPrunedSpongeAccepts_congr_of_outcome init starkModel sys b.toBounds true
    (fun _ => cap) fixed main run (fun q v h => (lookups q v h).1) ?_ covered accepted
  intro q v h
  obtain ⟨ans,x,key,hx⟩ := lookups q v h
  refine Eq.trans ?_ ans
  simp only [oracle, SpongeDbBridge.oracleOf, key, agree x (H x) hx]

theorem forged_congr (cap : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (bad : forged sys b init a H)
    (agree : ∀ x y, (x,y) ∈ OracleReplay.trace H (cleanProgram sys b init a) → G x = y) :
    forged sys b init a G :=
  ⟨accept_congr sys b init cap fixed main bad.2.1 bad.1 agree, bad.2⟩

end Cryptix.CertiAkita.V7.Sponge
