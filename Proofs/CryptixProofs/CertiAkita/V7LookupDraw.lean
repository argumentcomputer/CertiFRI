import CryptixProofs.CertiAkita.V7LookupDrawRound

/-!
# Shared β and γ of a physical multi-shard batch

After z₀ the verifier absorbs the complete pinned message. It then
absorbs β itself before sampling γ, and leaves γ pending for the
shard continuation. Each fresh squeeze begins at counter zero.
These equations are for any physical hash table and require no
assumption that the proof was accepted.
-/

namespace Cryptix.CertiAkita.V7.LookupDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark
open Cryptix.CertiBlake2b.P3Bridge
open Physical (Hash Sys State Key Reachable bytes Aborted challenger)
open V7Duplex (Attempt)

variable (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt)

abbrev shared := V7Duplex.shared (challenger H) (Physical.start H sys vk) sys a

abbrev betaInput := V7Duplex.lookupInput (challenger H) (Physical.start H sys vk) sys a

def betaKey : Key :=
  .absorb 2 (H (Physical.nextKey H sys vk a)) (bytes (pinnedMessage a.pinned))

def gammaKey : Key :=
  .absorb 3 (H (betaKey H sys vk a)) (bytes [.ext (shared H sys vk a).1])

abbrev gammaInput :=
  (challenger H).observe ((challenger H).sampleExt (betaInput H sys vk a)).2
    (.ext (shared H sys vk a).1)

attribute [local irreducible] Physical.challenger

theorem first_phase : Phase H (Physical.firstInput H sys vk a) 0
    (H (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)))
    (Physical.firstPending sys vk a) := by
  obtain ⟨msg,prev,r,_⟩ := Physical.first_data H vk sys a
  exact ⟨(Physical.reachable_start H sys vk).observeAll (batchFirstMessage sys a.batch.preamble),
    r,prev,msg⟩

theorem after_z (safe : ¬ Aborted H) :
    Phase H (V7Duplex.zDraw (challenger H) (Physical.start H sys vk) sys a).2
      1 (H (Physical.nextKey H sys vk a)) ByteArray.empty := by
  have nonempty : (Physical.firstPending sys vk a).size ≠ 0 := by
    rw [←(first_phase H sys vk a).message]
    exact Physical.first_nonempty H vk sys a
  exact (first_phase H sys vk a).sample nonempty safe

theorem beta_phase (safe : ¬ Aborted H) :
    Phase H (betaInput H sys vk a) 1 (H (Physical.nextKey H sys vk a))
      (bytes (pinnedMessage a.pinned)) :=
  (after_z H sys vk a safe).observe safe (pinnedMessage a.pinned)

theorem beta_key (safe : ¬ Aborted H) :
    Physical.absorbKey (betaInput H sys vk a).inner = betaKey H sys vk a :=
  (beta_phase H sys vk a safe).absorb

variable (safe : ¬ Aborted H)
    (ne : pinnedMessage (F := Goldilocks) (D := Digest64) a.pinned ≠ [])
include safe ne

theorem beta :
    OpeningDraw.read (streamAt H 2 (H (betaKey H sys vk a))) =
      some (shared H sys vk a).1.toModel :=
  (beta_phase H sys vk a safe).read (bytes_nonempty ne) safe

theorem after_beta :
    Phase H ((challenger H).sampleExt (betaInput H sys vk a)).2
      2 (H (betaKey H sys vk a)) ByteArray.empty :=
  (beta_phase H sys vk a safe).sample (bytes_nonempty ne) safe

theorem gamma_phase :
    Phase H (gammaInput H sys vk a) 2 (H (betaKey H sys vk a))
      (bytes [.ext (shared H sys vk a).1]) :=
  (after_beta H sys vk a safe ne).observe safe [.ext (shared H sys vk a).1]

theorem gamma_key :
    Physical.absorbKey (gammaInput H sys vk a).inner = gammaKey H sys vk a :=
  (gamma_phase H sys vk a safe ne).absorb

theorem gamma :
    OpeningDraw.read (streamAt H 3 (H (gammaKey H sys vk a))) =
      some (shared H sys vk a).2.1.toModel :=
  (gamma_phase H sys vk a safe ne).read (bytes_nonempty (List.cons_ne_nil _ _)) safe

theorem after_gamma :
    Phase H ((challenger H).sampleExt (gammaInput H sys vk a)).2
      3 (H (gammaKey H sys vk a)) ByteArray.empty :=
  (gamma_phase H sys vk a safe ne).sample (bytes_nonempty (List.cons_ne_nil _ _)) safe

theorem shared_phase :
    Phase H (shared H sys vk a).2.2 3 (H (gammaKey H sys vk a))
      (bytes [.ext (shared H sys vk a).2.1]) :=
  (after_gamma H sys vk a safe ne).observe safe [.ext (shared H sys vk a).2.1]

theorem lookup :
    OpeningDraw.read (streamAt H 2 (H (betaKey H sys vk a))) =
      some (shared H sys vk a).1.toModel ∧
    OpeningDraw.read (streamAt H 3 (H (gammaKey H sys vk a))) =
      some (shared H sys vk a).2.1.toModel :=
  ⟨beta H sys vk a safe ne,gamma H sys vk a safe ne⟩

end Cryptix.CertiAkita.V7.LookupDraw
