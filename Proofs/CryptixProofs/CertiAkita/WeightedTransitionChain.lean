import CryptixProofs.CertiAkita.WeightedTransitionRound

/-!
# Iteration from the first shifted entry to the last WHIR round

The link at each of k = 1, 2 and 3 carries the actual next weight,
root and scalar. The inverse implication uses the algebraic peeling
lemma at each of the three corresponding dimensions.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {c c' : TwoCursor} {t t' : V7Challenger}
  {v v' γ ρ : EF} {root root' : Digest64} {xs xs' : Array EF} {gs gs' : Array GluedClaim}
  {seed : Entry.Seed}

attribute [local irreducible] Entry.read Entry.atRound Inter.Open Inter.Link Inter.candidates

theorem chain (rest : WhirInterChain (whirOracleOfDbFor 5 D) Inter.ctx.pAct γ (some ρ)
      Inter.count 1 3 c t v root xs gs c' t' v' root' xs' gs')
    (keys : InterChainKeysInDbGen 5 D Inter.ctx.pAct γ (some ρ) Inter.count rest)
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Later.Hit seed D)
    (hm : ChMeta t 8 t.state .empty) {w : Query.Weight 20}
    (entry : Entry.read seed 1 D t.state = some ⟨root,w,v.toModel⟩) :
    let last : RoundEntryState 11 := ⟨root',Query.carry rest w,v'.toModel⟩
    ChMeta t' 26 t'.state .empty ∧ Entry.read seed 4 D t'.state = some last ∧
    (Inter.Open 4 D last → Inter.Open 1 D ⟨root,w,v.toModel⟩) := by
  cases keys with
  | cons k₁ ks =>
    obtain ⟨a,r₁,m₁⟩ := step (k := 1) (w := w) _ k₁ nc clean (by decide) (by decide) hm
      (Entry.atRound_eq seed (by decide +kernel) entry)
    cases ks with
    | cons k₂ ks =>
      obtain ⟨b,r₂,m₂⟩ := step (k := 2) _ k₂ nc clean (by decide) (by decide) m₁
        (Entry.atRound_eq seed (by decide +kernel) r₁)
      cases ks with
      | cons k₃ ks =>
        obtain ⟨c,r₃,m₃⟩ := step (k := 3) _ k₃ nc clean (by decide) (by decide) m₂
          (Entry.atRound_eq seed (by decide +kernel) r₂)
        cases ks
        refine ⟨m₃,r₃,fun open₄ => ?_⟩
        have h₃ := Inter.linked (by decide) (Inter.widths_at (k := 3) (by decide)).2 c open₄
        have h₂ := Inter.linked (by decide) (Inter.widths_at (k := 2) (by decide)).2 b h₃
        exact Inter.linked (by decide) (Inter.widths_at (k := 1) (by decide)).2 a h₂

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
