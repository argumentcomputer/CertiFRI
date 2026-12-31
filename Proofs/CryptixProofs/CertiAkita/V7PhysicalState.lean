import CryptixProofs.CertiAkita.V7PhysicalScan
import CryptixProofs.CertiAkita.V7DuplexBatch

/-!
# Replaying the transparent batch challenger with a physical oracle

The live challenger uses the same rejection flag and pending observation
buffer as the executable v7 verifier. Only the two personalized batch
hash roles are queried. Calls are compared on their reachable domain
tags. Success and rejection branches preserve those tags.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air

abbrev State := V7BatchChState
abbrev Sys := V7Duplex.Sys
abbrev Obs := V7Duplex.Obs

def draw : V7Challenger × Option GoldilocksExt5 → GoldilocksExt5 × State
  | (c,some a) => (a,⟨c,true⟩)
  | (c,none) => (0,⟨c,false⟩)

def low (r : V7Challenger × UInt64) (b : ℕ) : ℕ × State :=
  let v := if b == 0 then (0:UInt64) else r.2 &&& ((1 <<< b.toUInt64)-1)
  (v.toNat,⟨r.1,true⟩)

def challenger (H : Hash) : Challenger State Goldilocks GoldilocksExt5 Digest64 where
  observe := v7BatchChallenger.observe
  sampleExt s := if !s.ok then (0,s) else draw ((extensionCall s.inner).run H)
  sampleBits s b := if !s.ok then (0,s) else low ((word s.inner).run H) b
  ok s := s.ok

def header (vk : Digest64) : List Obs :=
  [observeNat 5,observeNat 1,observeNat 3,.digest vk]

def initial (H : Hash) (seed : ByteArray) (vk : Digest64) :=
  (challenger H).observeAll ⟨(seedCall seed).run H,true⟩ (header vk)

def start (H : Hash) (sys : Sys) (vk : Digest64) :=
  initial H (v7BatchSeedBytes 0 sys.fri) vk

def Valid (s : State) := Tagged s.inner

variable {s : State}

theorem observe_eq (H : Hash) (s : State) (o : Obs) :
    (challenger H).observe s o = v7BatchChallenger.observe s o := rfl

theorem observations_eq (H : Hash) (s : State) (os : List Obs) :
    (challenger H).observeAll s os = v7BatchChallenger.observeAll s os := by
  unfold Challenger.observeAll
  exact congrArg (fun g => os.foldl g s) (funext fun t => funext (observe_eq H t))

attribute [local irreducible] concrete extensionCall V7Challenger.sampleExt5Aux

theorem initial_eq (seed : ByteArray) (vk : Digest64) :
    initial concrete seed vk = v7BatchInit seed vk := by
  rw [initial, observations_eq,seedCall_eq,v7BatchInit,header]

theorem start_eq (sys : Sys) (vk : Digest64) :
    start concrete sys vk = V7Duplex.start sys vk := initial_eq _ _

theorem Valid.observe (h : Valid s) (o : Obs) : Valid (v7BatchChallenger.observe s o) := by
  cases o <;> cases ok : s.ok <;>
    simp only [v7BatchChallenger,ok,Bool.not_false,Bool.not_true,ite_true,
      Bool.false_eq_true,ite_false] <;> exact h

theorem Valid.observeAll (h : Valid s) (os : List Obs) :
    Valid (v7BatchChallenger.observeAll s os) := by
  unfold Challenger.observeAll
  induction os generalizing s with
  | nil => exact h
  | cons o os ih => exact ih (h.observe o)

theorem valid_initial (H : Hash) (seed : ByteArray) (vk : Digest64) :
    Valid (initial H seed vk) := by
  rw [initial, observations_eq]
  exact Valid.observeAll (s := ⟨(seedCall seed).run H,true⟩) (tagged_seedCall H seed) (header vk)

theorem valid_start (H : Hash) (sys : Sys) (vk : Digest64) :
    Valid (start H sys vk) := valid_initial ..

theorem extension_sample_eq (h : Valid s) :
    (challenger concrete).sampleExt s = v7BatchChallenger.sampleExt s := by
  simp only [challenger,v7BatchChallenger,extension_eq h]
  split
  · rfl
  · generalize V7Challenger.sampleExt5Aux 64 s.inner = r
    rcases r with ⟨c,_|x⟩ <;> rfl

theorem Valid.extension (h : Valid s) :
    Valid (v7BatchChallenger.sampleExt s).2 := by
  have t : Tagged (V7Challenger.sampleExt5Aux 64 s.inner).1 := Tagged.extension h
  simp only [v7BatchChallenger]
  split
  · exact h
  · generalize V7Challenger.sampleExt5Aux 64 s.inner = r at *
    rcases r with ⟨c,_|x⟩ <;> exact t

theorem bits_eq (h : Valid s) (b : ℕ) :
    (challenger concrete).sampleBits s b = v7BatchChallenger.sampleBits s b := by
  simp only [challenger,v7BatchChallenger,word_eq h,V7Challenger.sampleBits,low]
  split_ifs <;> rfl

theorem Valid.bits (h : Valid s) (b : ℕ) : Valid (v7BatchChallenger.sampleBits s b).2 := by
  rw [← bits_eq h]
  simp only [challenger,word_eq h]
  split
  · exact h
  · exact Tagged.word h

theorem witness_eq (h : Valid s) (pow : ℕ) (w : Goldilocks) :
    (challenger concrete).checkWitness s pow w = v7BatchChallenger.checkWitness s pow w := by
  have ok : (challenger concrete).ok = v7BatchChallenger.ok := rfl
  simp only [Challenger.checkWitness,ok,observe_eq,bits_eq (h.observe (.base w))]

theorem Valid.witness (h : Valid s) (pow : ℕ) (w : Goldilocks) :
    Valid (v7BatchChallenger.checkWitness s pow w).2 := by
  unfold Challenger.checkWitness
  split_ifs
  · exact h
  · exact h
  · exact (h.observe (.base w)).bits _

attribute [local irreducible] challenger v7BatchChallenger

theorem indices_eq (h : Valid s) (b n : ℕ) :
    (challenger concrete).sampleIndices b n s = v7BatchChallenger.sampleIndices b n s := by
  induction n generalizing s with
  | zero => simp only [Challenger.sampleIndices]
  | succ n ih => simp only [Challenger.sampleIndices,bits_eq h,ih (h.bits b)]

end Cryptix.CertiAkita.V7.Physical
