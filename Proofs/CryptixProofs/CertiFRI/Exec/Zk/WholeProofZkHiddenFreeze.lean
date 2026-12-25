import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoResidRun
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoLayOpens

/-!
# Freezing an algebraic part at the run's challenges

The memoized prover reads every field of its algebraic part only at the challenges its run
draws. An algebraic part `y` that agrees with `x` at the challenges of the programmed run of `x`
therefore has the programmed run of `x` (`progEq_proofMO_agree`).

`freezeAlg x c₀ A₀ O₀ F₀` makes every field constant in the challenges: the committed matrices of
`x` at `c₀`, round `i` built from the first `i` folding challenges of `c₀`, and the absorbed
values `A₀`, `O₀`, `F₀`. When the run of `x` draws the challenges `c₀` and `x` takes the values
`A₀`, `O₀`, `F₀` there, the frozen part has the programmed run of `x`
(`progEq_proofMO_freeze`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Programmed runs of composed computations -/

section Comp

theorem progEq_refl {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) (ω : List Digest) :
    ProgEq c c l ω :=
  ⟨rfl, rfl, Iff.rfl⟩

theorem progEq_of_eq {α : Type} {c c' : OracleComp ByteAns α} (h : c = c') (l : Log ByteAns)
    (ω : List Digest) : ProgEq c c' l ω :=
  h ▸ progEq_refl c l ω

/-- Two binds have the same programmed run when their first parts have and their
continuations have at the result of the first. -/
theorem progEq_bind {α β : Type} {c c' : OracleComp ByteAns α}
    {g g' : α → OracleComp ByteAns β} {l : Log ByteAns} {ω : List Digest}
    (h : ProgEq c c' l ω)
    (hg : ProgEq (g (progRun c' l ω).1) (g' (progRun c' l ω).1) (progRun c' l ω).2
      (progRest c' l ω)) :
    ProgEq (c.bind g) (c'.bind g') l ω := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rw [progRun_bind₂, progRun_bind₂, h1, h2, g1]
  · rw [progRest_bind₂, progRest_bind₂, h1, h2, g2]
  · rw [progFresh_bind_iff, progFresh_bind_iff, h1, h2, h3, g3]

theorem mapO_congr {α β : Type} {f g : α → OracleComp ByteAns β} :
    ∀ {L : List α}, (∀ a ∈ L, f a = g a) → mapO f L = mapO g L
  | [], _ => rfl
  | a :: as, h => by
    simp only [mapO, h a List.mem_cons_self,
      mapO_congr (fun b hb => h b (List.mem_cons_of_mem a hb))]

end Comp

/-! ## The programmed folding phase -/

section FriRun

variable (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext)
  (bits fuel : ℕ) (s : ChallengerState) (l : Log ByteAns) (ω : List Digest)

theorem progRun_friRunMO_succ (i : ℕ) : ∃ t,
    (progRun (friRunMO alg salts ch sched bits fuel s (i + 1)) l ω).1.2 =
      (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.2 ++
        [((progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.1, t)] := by
  simp only [friRunMO, progRun_bind₂, progRun_pure]
  exact ⟨_, rfl⟩

theorem progRun_friRunMO_betas_succ (i : ℕ) : ∃ b,
    (progRun (friRunMO alg salts ch sched bits fuel s (i + 1)) l ω).1.1.betas.toList =
      (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.1.betas.toList ++ [b] := by
  simp only [friRunMO, friStepMO, progRun_bind₂, progRun_pure, Array.toList_push]
  exact ⟨_, rfl⟩

theorem length_progRun_friRunMO : ∀ i,
    (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.2.length = i
  | 0 => rfl
  | i + 1 => by
    obtain ⟨t, ht⟩ := progRun_friRunMO_succ alg salts ch sched bits fuel s l ω i
    rw [ht, List.length_append, length_progRun_friRunMO i, List.length_singleton]

theorem length_progRun_friRunMO_betas : ∀ i,
    (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.1.betas.toList.length = i
  | 0 => rfl
  | i + 1 => by
    obtain ⟨b, hb⟩ := progRun_friRunMO_betas_succ alg salts ch sched bits fuel s l ω i
    rw [hb, List.length_append, length_progRun_friRunMO_betas i, List.length_singleton]

/-- The run kept before round `i` is the run after `i` rounds. -/
theorem nthD_progRun_friRunMO : ∀ n i, i < n →
    ∀ d, (nthD (progRun (friRunMO alg salts ch sched bits fuel s n) l ω).1.2 i d).1 =
      (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.1
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h, d => by
    obtain ⟨t, ht⟩ := progRun_friRunMO_succ alg salts ch sched bits fuel s l ω n
    rw [ht]
    by_cases hin : i < n
    · rw [nthD_append_lt _ _ _ _ (by rw [length_progRun_friRunMO]; exact hin)]
      exact nthD_progRun_friRunMO n i hin d
    · obtain rfl : i = n := by omega
      rw [nthD_append_of_length (length_progRun_friRunMO alg salts ch sched bits fuel s l ω i)]

theorem take_progRun_friRunMO_betas : ∀ n i, i ≤ n →
    (progRun (friRunMO alg salts ch sched bits fuel s n) l ω).1.1.betas.toList.take i =
      (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.1.betas.toList
  | n, i, hi => by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases hin : i = n + 1
      · subst hin
        exact List.take_of_length_le
          (le_of_eq (length_progRun_friRunMO_betas alg salts ch sched bits fuel s l ω _))
      · obtain ⟨b, hb⟩ := progRun_friRunMO_betas_succ alg salts ch sched bits fuel s l ω n
        rw [hb, List.take_append_of_le_length
          (by rw [length_progRun_friRunMO_betas]; omega), ih (by omega)]

/-- **The folding challenges before round `i`** of a programmed run are the first `i` of its
final ones. -/
theorem progRun_friRunMO_betas_eq {n i : ℕ} (hi : i ≤ n) :
    (progRun (friRunMO alg salts ch sched bits fuel s i) l ω).1.1.betas =
      betasBefore (progRun (friRunMO alg salts ch sched bits fuel s n) l ω).1.1.betas i := by
  unfold betasBefore
  rw [take_progRun_friRunMO_betas alg salts ch sched bits fuel s l ω n i hi,
    Array.toArray_toList]

/-- The run the FRI part keeps before round `i` carries the first `i` folding challenges. -/
theorem nthD_progRun_friOutMO_betas (params : FriParams) (claims : Array
    (CommitmentOpening Ext Digest)) {i : ℕ}
    (hi : i < (scheduleOfShape params (claimShape claims)).length) (d) :
    (nthD (progRun (friOutMO params alg salts ch fuel claims s) l ω).1.2 i d).1.betas =
      betasBefore (progRun (friOutMO params alg salts ch fuel claims s) l ω).1.1.rounds.betas
        i := by
  simp only [friOutMO, progRun_bind₂, progRun_pure]
  rw [nthD_progRun_friRunMO _ _ _ _ _ _ _ _ _ _ _ hi, progRun_friRunMO_betas_eq _ _ _ _ _ _ _ _ _
    hi.le]

end FriRun

/-! ## Agreement at the run's challenges -/

section Agree

variable (x y : HidingAlg) (salts : HidingSalts)

theorem progEq_friRunMO (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) (l : Log ByteAns) (ω : List Digest) : ∀ n,
    (∀ i < n, y.friRound ch sched
        (progRun (friRunMO x salts ch sched bits fuel s i) l ω).1.1.betas i =
      x.friRound ch sched (progRun (friRunMO x salts ch sched bits fuel s i) l ω).1.1.betas i) →
    ProgEq (friRunMO y salts ch sched bits fuel s n) (friRunMO x salts ch sched bits fuel s n) l ω
  | 0, _ => progEq_refl _ _ _
  | n + 1, h => by
    refine progEq_bind (progEq_friRunMO ch sched bits fuel s l ω n
      fun i hi => h i (Nat.lt_succ_of_lt hi)) (progEq_of_eq ?_ _ _)
    have e : friStepMO y salts ch sched bits fuel n
        (progRun (friRunMO x salts ch sched bits fuel s n) l ω).1.1 =
        friStepMO x salts ch sched bits fuel n
          (progRun (friRunMO x salts ch sched bits fuel s n) l ω).1.1 := by
      unfold friStepMO
      rw [h n (Nat.lt_succ_self n)]
    rw [e]

theorem progEq_friOutMO (params : FriParams) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) (l : Log ByteAns)
    (ω : List Digest)
    (Fo : (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) ×
      Log ByteAns)
    (hFo : progRun (friOutMO params x salts ch fuel claims s) l ω = Fo)
    (hR : ∀ i < (scheduleOfShape params (claimShape claims)).length,
      y.friRound ch Fo.1.1.sched (nthD Fo.1.2 i (Fo.1.1.rounds, [])).1.betas i =
        x.friRound ch Fo.1.1.sched (nthD Fo.1.2 i (Fo.1.1.rounds, [])).1.betas i)
    (hF : y.finalPoly ch Fo.1.1.sched Fo.1.1.rounds.betas =
      x.finalPoly ch Fo.1.1.sched Fo.1.1.rounds.betas) :
    ProgEq (friOutMO params y salts ch fuel claims s) (friOutMO params x salts ch fuel claims s)
      l ω := by
  subst hFo
  simp only [friOutMO, progRun_bind₂, progRun_pure] at hR hF
  unfold friOutMO
  refine progEq_bind (progEq_refl _ _ _) ?_
  refine progEq_bind (progEq_friRunMO x y salts ch _ _ fuel _ _ _ _ fun i hi => ?_) ?_
  · have := hR i hi
    rwa [nthD_progRun_friRunMO _ _ _ _ _ _ _ _ _ _ _ hi] at this
  · refine progEq_of_eq ?_ _ _
    rw [hF]

theorem progEq_starkRunMO (pk : ProvingKey) (cl : ByteZk.Claims) (l : Log ByteAns)
    (ω : List Digest) (S : (StarkRun × NodeTable × NodeTable × NodeTable) × Log ByteAns)
    (hS : progRun (starkRunMO pk x salts cl) l ω = S) (h1 : y.stage1 = x.stage1)
    (h2 : y.stage2 S.1.1.ch.beta S.1.1.ch.gamma = x.stage2 S.1.1.ch.beta S.1.1.ch.gamma)
    (hA : y.accs S.1.1.ch.beta S.1.1.ch.gamma = x.accs S.1.1.ch.beta S.1.1.ch.gamma)
    (hQ : y.quotient S.1.1.ch.beta S.1.1.ch.gamma S.1.1.ch.alpha =
      x.quotient S.1.1.ch.beta S.1.1.ch.gamma S.1.1.ch.alpha) :
    ProgEq (starkRunMO pk y salts cl) (starkRunMO pk x salts cl) l ω := by
  subst hS
  simp only [starkRunMO, progRun_bind₂, progRun_pure] at h2 hA hQ
  unfold starkRunMO
  rw [h1]
  refine progEq_bind (progEq_refl _ _ _) ?_
  refine progEq_bind (progEq_refl _ _ _) ?_
  rw [h2]
  refine progEq_bind (progEq_refl _ _ _) ?_
  rw [hA]
  refine progEq_bind (progEq_refl _ _ _) ?_
  rw [hQ]
  exact progEq_refl _ _ _

/-- **Agreement at the run's challenges.** An algebraic part `y` that agrees with `x` at the
challenges of the programmed run of `x` (its STARK run `S`, its FRI run `Fo`) has the same
programmed run. -/
theorem progEq_proofMO_agree (pk : ProvingKey) (cl : ByteZk.Claims) (fuel : ℕ)
    (fx : NodeTable) (l : Log ByteAns) (ω : List Digest)
    (S : (StarkRun × NodeTable × NodeTable × NodeTable) × Log ByteAns)
    (hS : progRun (starkRunMO pk x salts cl) l ω = S)
    (Fo : (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) ×
      Log ByteAns)
    (hFo : progRun (friOutMO pk.pub.sys.fri x salts S.1.1.ch fuel
      (claimsOfRun pk.pub S.1.1 (x.opened S.1.1.ch)) S.1.1.state) S.2
      (progRest (starkRunMO pk x salts cl) l ω) = Fo)
    (h1 : y.stage1 = x.stage1)
    (h2 : y.stage2 S.1.1.ch.beta S.1.1.ch.gamma = x.stage2 S.1.1.ch.beta S.1.1.ch.gamma)
    (hA : y.accs S.1.1.ch.beta S.1.1.ch.gamma = x.accs S.1.1.ch.beta S.1.1.ch.gamma)
    (hQ : y.quotient S.1.1.ch.beta S.1.1.ch.gamma S.1.1.ch.alpha =
      x.quotient S.1.1.ch.beta S.1.1.ch.gamma S.1.1.ch.alpha)
    (hO : y.opened S.1.1.ch = x.opened S.1.1.ch)
    (hR : ∀ i < (scheduleOfShape pk.pub.sys.fri
        (claimShape (claimsOfRun pk.pub S.1.1 (x.opened S.1.1.ch)))).length,
      y.friRound S.1.1.ch Fo.1.1.sched (nthD Fo.1.2 i (Fo.1.1.rounds, [])).1.betas i =
        x.friRound S.1.1.ch Fo.1.1.sched (nthD Fo.1.2 i (Fo.1.1.rounds, [])).1.betas i)
    (hF : y.finalPoly S.1.1.ch Fo.1.1.sched Fo.1.1.rounds.betas =
      x.finalPoly S.1.1.ch Fo.1.1.sched Fo.1.1.rounds.betas) :
    ProgEq (hidingSingleProofMOWith pk y salts cl fuel fx)
      (hidingSingleProofMOWith pk x salts cl fuel fx) l ω := by
  unfold hidingSingleProofMOWith
  refine progEq_bind (progEq_starkRunMO x y salts pk cl l ω S hS h1 h2 hA hQ) ?_
  dsimp only
  rw [hS, hO]
  refine progEq_bind (progEq_friOutMO x y salts _ _ fuel _ _ _ _ Fo hFo hR hF) ?_
  refine progEq_of_eq ?_ _ _
  rw [hFo]
  have hin : inputPairs pk y salts S.1.1.ch S.1.2.1 S.1.2.2.1 S.1.2.2.2 fx =
      inputPairs pk x salts S.1.1.ch S.1.2.1 S.1.2.2.1 S.1.2.2.2 fx := by
    unfold inputPairs
    rw [h1, h2, hQ]
  rw [hin, mapO_congr (L := List.range _) fun i hi => by rw [hR i (List.mem_range.mp hi)]]

end Agree

/-! ## The frozen algebraic part -/

section Freeze

/-- **The algebraic part `x` frozen at the challenges `c₀`**: the committed matrices of `x` at
`c₀`, round `i` built from the first `i` folding challenges of `c₀`, and the absorbed values
`A₀`, `O₀`, `F₀`, whatever the challenges. -/
def freezeAlg (x : HidingAlg) (c₀ : RunChal) (A₀ : Array Ext) (O₀ : Opened) (F₀ : Array Ext) :
    HidingAlg where
  stage1 := x.stage1
  stage2 _ _ := x.stage2 c₀.stark.beta c₀.stark.gamma
  accs _ _ := A₀
  quotient _ _ _ := x.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha
  opened _ := O₀
  friRound _ _ _ i := x.friRound c₀.stark c₀.sched (betasBefore c₀.betas i) i
  finalPoly _ _ _ := F₀

/-- **The frozen part has the programmed run of `x`** when the run of `x` draws the challenges
`c₀` and `x` takes the absorbed values `A₀`, `O₀`, `F₀` at them. -/
theorem progEq_proofMO_freeze (pk : ProvingKey) (x : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (fuel : ℕ) (fx : NodeTable) (l : Log ByteAns) (ω : List Digest)
    (c₀ : RunChal) (A₀ : Array Ext) (O₀ : Opened) (F₀ : Array Ext)
    (hc : chalOfPair ((progRun (chalPrefixMO x salts pk cl fuel) l ω).1.1.1,
      (progRun (chalPrefixMO x salts pk cl fuel) l ω).1.2.1) = c₀)
    (hA : x.accs c₀.stark.beta c₀.stark.gamma = A₀) (hO : x.opened c₀.stark = O₀)
    (hF : x.finalPoly c₀.stark c₀.sched c₀.betas = F₀) :
    ProgEq (hidingSingleProofMOWith pk (freezeAlg x c₀ A₀ O₀ F₀) salts cl fuel fx)
      (hidingSingleProofMOWith pk x salts cl fuel fx) l ω := by
  obtain ⟨S, hS⟩ : ∃ S, progRun (starkRunMO pk x salts cl) l ω = S := ⟨_, rfl⟩
  obtain ⟨Fo, hFo⟩ : ∃ Fo, progRun (friOutMO pk.pub.sys.fri x salts S.1.1.ch fuel
      (claimsOfRun pk.pub S.1.1 (x.opened S.1.1.ch)) S.1.1.state) S.2
      (progRest (starkRunMO pk x salts cl) l ω) = Fo := ⟨_, rfl⟩
  have hc' : chalOfPair (S.1.1, Fo.1.1) = c₀ := by
    rw [← hc, ← hFo, ← hS]
    simp only [chalPrefixMO, progRun_bind₂, progRun_pure]
  subst hc'
  refine progEq_proofMO_agree x _ salts pk cl fuel fx l ω S hS Fo hFo rfl rfl hA.symm rfl
    hO.symm (fun i hi => ?_) hF.symm
  have hb := nthD_progRun_friOutMO_betas x salts S.1.1.ch fuel S.1.1.state S.2
    (progRest (starkRunMO pk x salts cl) l ω) pk.pub.sys.fri _ hi (Fo.1.1.rounds, [])
  rw [hFo] at hb
  rw [hb]
  rfl

end Freeze

end Cryptix.CertiFRI.Zk.WholeProof
