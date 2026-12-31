import CryptixProofs.CertiAkita.WeightedQueryEntry
import CryptixProofs.CertiAkita.WeightedQueryGlueChain
import CryptixProofs.CertiAkita.WeightedEntry

/-!
# First authenticated weighted transition

Pin the next entry to the actual outgoing root, shifted weight and
claim. The new statement concerns one degree-bounded polynomial on
the next domain. Recovering that statement is the only opening premise
for pulling this round back through the three weighted folds.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear
open scoped Classical

variable {D : Table} {scope : Scope} {c : TwoCursor} {t : V7Challenger}
  {v : EF} {root : Digest64} {γ ρ : EF}

theorem lawful (scope : Scope) : Entry.Lawful (seed scope) :=
  ⟨seed_root scope,seed_stable scope⟩

def firstEntry (rd : Round D c t v root γ ρ) (w : Weight 23) : RoundEntryState 20 :=
  ⟨rd.nextRoot,shiftRound rd w,rd.claimOut.toModel⟩

def actual (s : Instance) (ρ γ : EF) (w : Weight 23) (u : Updates) : Third :=
  ⟨Peel.folded s ρ.toModel γ.toModel u,(u.afterThree w).weight,(u.value 3).toModel⟩

theorem same_updates (rd : Round D c t v root γ ρ) (u : Updates) (run : u.Replay D c t v) :
    rd.t1 = u.ch 3 ∧ rd.claim1 = u.value 3 ∧ rd.roundAlphas = u.alphas := by
  have e := Option.some.inj (rd.hsc.symm.trans run.2.2.2.1)
  exact ⟨(Prod.mk.inj (Prod.mk.inj e).2).1,
    Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2⟩

private theorem folds_eq (xs : Array EF) (w : Weight 23) (u : Updates)
    (same : xs = u.alphas) : threeFolds xs w = (u.afterThree w).weight := by
  have each (i : Fin 3) : xs[i.val]! = u.alpha i := by
    rw [same,getElem!_pos _ _ (by rw [u.len];exact i.isLt)]
    rfl
  rw [threeFolds,show xs[0]! = u.alpha 0 from each 0,show xs[1]! = u.alpha 1 from each 1,
    show xs[2]! = u.alpha 2 from each 2]
  rfl

theorem entry_eq (nc : ¬DbHasCollision whirObs D)
    (rd : Round D c t v root γ ρ) (k : Keys rd) (aligned : Alignment rd k)
    (u : Updates) (run : u.Replay D c t v)
    (point targets : Array EF) (em : ExtraMaskOpening) (mask : EF) (w : Weight 23) :
    let a := fromDb D root point targets em mask
    entry (atShift rd (actual a ρ γ w u)) k.yPow rd.shiftRand = firstEntry rd w := by
  intro a
  obtain ⟨_,claimEq,alphas⟩ := same_updates rd u run
  have eq := shifted rd k aligned nc u alphas point targets em mask
  rw [claimEq] at eq
  have points : (fun j : Fin 123 => (rd.foldedQueries[j.val]!).1.toModel) =
      Peel.pts (indices k.yPow) := by
    funext j
    exact (folded_points rd k aligned nc u alphas point targets em mask j).1
  rw [firstEntry,shiftRound,folds_eq _ _ _ alphas,points,eq]
  rfl

attribute [local irreducible] readThird seed fromDb Peel.nextList Inter.candidates

theorem list_eq (D : Table) (root : Digest64) :
    Inter.candidates 1 D root = Peel.nextList D root := by
  unfold Inter.candidates Inter.stage Inter.ctx Peel.nextList Peel.rcNext dbRound1JohnsonList
  rfl

theorem next_open (rd : Round D c t v root γ ρ)
    (k : Keys rd) (clean : ¬Trouble (joint scope) D)
    (u : Updates) (run : u.Replay D c t v)
    (point targets : Array EF) (em : ExtraMaskOpening) (mask : EF) (w : Weight 23)
    (read : readThird scope D (u.ch 3).state =
      some (actual (fromDb D root point targets em mask) ρ γ w u))
    (lines : Peel.Clean (fromDb D root point targets em mask) ρ.toModel γ.toModel u) :
    seed scope D rd.t6.state = some (firstEntry rd w) ∧
    (Inter.Open 1 D (firstEntry rd w) →
      Continued (fromDb D root point targets em mask) ρ γ u w) := by
  let s := fromDb D root point targets em mask
  have nc : ¬DbHasCollision whirObs D := fun h => clean (.inl h)
  have same := (same_updates rd u run).1
  have hm : ChMeta rd.t1 5 rd.t1.state .empty := by rw [same];exact run.2.2.2.2.2
  have ok := aligned rd k clean hm
  rw [← same] at read
  obtain ⟨out,query,shift⟩ := advance rd k clean ok read
  have eq := entry_eq nc rd k ok u run point targets em mask w
  rw [eq] at out
  refine ⟨by rw [k.hMetaOut.2.2.2.1];exact out,?_⟩
  intro next
  rw [← eq] at next
  obtain ⟨P,hp,claim⟩ := next
  apply Peel.continued_of_shift (s := s) (ρ := ρ) (γ := γ) (u := u) (w := w)
    (x := (rd.nextOod[0]!).1.toModel) (y := (rd.nextOod[0]!).2.toModel)
    (z := (rd.nextOod[1]!).1.toModel) (t := (rd.nextOod[1]!).2.toModel)
    (q := indices k.yPow) (r := rd.shiftRand.toModel) lines ok.unique query shift
  refine ⟨P,?_,claim.symm⟩
  rw [list_eq] at hp
  dsimp only [entry,atShift,atRoot] at hp
  exact hp

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
