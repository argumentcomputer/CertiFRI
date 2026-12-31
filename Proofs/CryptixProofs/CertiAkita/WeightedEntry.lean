import CryptixProofs.CertiAkita.WeightedInter
import CryptixProofs.CertiAkita.WeightedRecorderLinkStable

/-!
# Intermediate WHIR entries from a weighted round-one seed

Only the schedule is taken from `Inter.ctx`. The first entry, including
its folded weight and public claim, is supplied by the weighted setup
and round-zero extraction. All subsequent transitions use WHIR's
standard intermediate readers.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Entry

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

abbrev Seed := Table → Digest64 → Option (RoundEntryState 20)

def Steady {α : Type} (f : Table → Digest64 → Option α) : Prop :=
  ∀ (D : Table) (x : WhirQromX) (u : WhirQromY) (s : Digest64),
    ¬ DbHasCollision whirObs D → D x = none → u 0 ∉ touched D → u 0 ≠ s →
    f (Function.update D x (some u)) s = f D s

def Lawful (seed : Seed) : Prop :=
  (∀ D st e, seed D st = some e → e.root ∈ dbMentionedDigests D) ∧ Steady seed

theorem Lawful.mem {seed : Seed} (law : Lawful seed) :
    ∀ D st e, seed D st = some e → e.root ∈ dbMentionedDigests D := law.1

theorem Lawful.stable {seed : Seed} (law : Lawful seed) : Steady seed := law.2

def read (seed : Seed) :
    (k : ℕ) → Table → Digest64 → Option (RoundEntryState (Inter.ctx.mAt k))
  | 0, _, _ => none
  | 1, D, s => seed D s
  | k+2, D, s =>
    if h : k+1 < Inter.ctx.numRounds then
      dbInterNextEntryGen Inter.ctx (k+1)
        (fun D' s' => (read seed (k+1) D' s').map
          (castRoundEntry (WhirQromGenCtx.OK.mAt_step h)))
        (6*(k+1)+2).toUInt64 D s
    else none

def atRound (seed : Seed) (k : ℕ) :
    Table → Digest64 → Option (RoundEntryState (Inter.ctx.mAt (k+1)+3)) :=
  fun D s =>
    if h : k < Inter.ctx.numRounds then
      (read seed k D s).map (castRoundEntry (WhirQromGenCtx.OK.mAt_step h))
    else none

def beforeTerminal (seed : Seed) : Table → Digest64 → Option (InterSc3State 8) :=
  dbInterSc3 (atRound seed 4) 26

theorem read_one (seed : Seed) (D : Table) (st : Digest64) :
    read seed 1 D st = seed D st := by rw [read]

theorem read_succ (seed : Seed) {k : ℕ} (lo : 1 ≤ k) (hi : k < 5)
    (D : Table) (s : Digest64) :
    read seed (k+1) D s =
      dbInterNextEntryGen Inter.ctx k (atRound seed k) (6*k+2).toUInt64 D s := by
  cases k with
  | zero => contradiction
  | succ k =>
    have h : k + 1 < Inter.ctx.numRounds := hi.trans_eq Inter.rounds.symm
    rw [read,dite_eq_left h]
    congr 1
    funext D' s'
    unfold atRound
    rw [dite_eq_left h]

theorem atRound_eq (seed : Seed) {k : ℕ} {D : Table} {st : Digest64}
    {e : RoundEntryState (Inter.ctx.mAt k)} (hk : k < Inter.ctx.numRounds)
    (h : read seed k D st = some e) :
    atRound seed k D st = some (castRoundEntry (WhirQromGenCtx.OK.mAt_step hk) e) := by
  rw [atRound,dite_eq_left hk,h,Option.map_some]

end Cryptix.CertiAkita.BlindedHop.Weighted.Entry
