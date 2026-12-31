import CryptixProofs.CertiAkita.V7Clean

/-!
# Restricting successful batches to the bounded query set

The first oracle can answer every query, including unbounded row
arrays. Its accepting log determines a finite set of inputs on which
the second oracle must agree. This allows changing a default on
unreachable labels in either direction.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open scoped Classical Cryptix.CertiAkita.V7.Sponge

open Cryptix.CertiFRI.Oracle OracleComp

private theorem record {F E D K U α : Type} [DecidableEq F] [DecidableEq E]
    [DecidableEq D] [DecidableEq K] {nr ns w : ℕ}
    (enc : SpongeQuery (SpongeStarkMsg F E D) D (HashQuery K D) → Option U)
    (f g : ∀ q, STAnsSponge F E D K nr ns w q)
    (same : ∀ q, (enc q).isSome → f q = g q)
    (c : OracleComp (STAnsSponge F E D K nr ns w) α)
    (inside : CompInDomain enc c f) (l : Log (STAnsSponge F E D K nr ns w))
    (prev : ∀ x y, l.dlookup x = some y → f x = y ∧ g x = y) :
    ∃ l', Outcome c l (c.run f) l' ∧
      ∀ x y, l'.dlookup x = some y → f x = y ∧ g x = y := by
  induction c generalizing l with
  | pure a => exact ⟨l,⟨rfl,rfl⟩,prev⟩
  | queryBind q k ih =>
    obtain ⟨hq,rest⟩ := inside
    cases earlier : l.dlookup q with
    | some a =>
      have val := (prev _ _ earlier).1
      obtain ⟨out,ok,agree⟩ := ih (f q) rest l prev
      refine ⟨out,(outcome_queryBind_of_lookup earlier ..).mpr ?_,agree⟩
      rw [← val]
      exact ok
    | none =>
      have added : ∀ x y, (l ++ [⟨q,f q⟩] : Log (STAnsSponge F E D K nr ns w)).dlookup x =
          some y → f x = y ∧ g x = y := by
        intro x y hy
        rw [List.dlookup_append] at hy
        cases old : l.dlookup x with
        | some a =>
          rw [old,Option.some_or,Option.some.injEq] at hy
          exact hy ▸ prev _ _ old
        | none =>
          rw [old,Option.none_or] at hy
          by_cases eq : x = q
          · subst x
            rw [List.dlookup_cons_eq,Option.some.injEq] at hy
            exact ⟨hy,(same q hq).symm.trans hy⟩
          · rw [List.dlookup_cons_ne _ _ eq] at hy
            contradiction
      obtain ⟨out,ok,agree⟩ := ih (f q) rest _ added
      exact ⟨out,(outcome_queryBind_of_fresh earlier ..).mpr ⟨f q,ok⟩,agree⟩

variable (sys : System5) (b : BatchBounds) (init : Digest64) (a : Sponge.Attempt)

abbrev Oracle (sys : System5) :=
  ∀ q, STAnsSponge Goldilocks GoldilocksExt5 Digest64 Fp5Model 32 (sys.fri.numQueries+1) 32 q

theorem transfer (f g : Oracle sys) (same : ∀ q, (Sponge.encode sys b q).isSome → f q = g q)
    (arity : 0 < sys.fri.maxLogArity) (fixed : sys.FixedOk)
    (main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (covered : BatchCoveredPinned sys b.toBounds a)
    (ok : batchPinnedPrunedSpongeAccepts init starkModel sys true f a = true) :
    batchPinnedPrunedSpongeAccepts init starkModel sys true g a = true := by
  have inside := compInDomain_batchComp_of_accepts init starkModel sys b.toBounds true
    (fun _ => arity) fixed f a ok covered
  obtain ⟨log,out,agree⟩ := record (Sponge.encode sys b) f g same _ inside [] (by simp)
  exact batchPinnedPrunedSpongeAccepts_congr_of_outcome init starkModel sys b.toBounds true
    (fun _ => arity) fixed main out (fun q v h => (agree q v h).1)
    (fun q v h => (agree q v h).2) covered ok

end Cryptix.CertiAkita.V7.WireHash
