import CryptixProofs.CertiAkita.V7RecoverTensorPhase
import CryptixProofs.CertiAkita.V7MainDrawSize
import CryptixProofs.CertiAkita.V7TailFrame

/-!
# The sixth full v7 absorption

The message is exactly the array of opening values in claim order.
The decoder derives the number of quintic elements from the byte
length, verifies all five coordinates and consumes the entire input.
The recovered challenger state feeds the original commitment loop.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open PcsStep (Frame)

def valuesBytes (xs : Array GoldilocksExt5) := Physical.bytes (xs.toList.map .ext)

theorem values_size (xs : Array GoldilocksExt5) : (valuesBytes xs).size = 40 * xs.size := by
  rw [valuesBytes,MainDraw.ext_list,Array.length_toList]

section Decode

open Cryptix.CertiFRI.P3.Wire

def readValues? (bs : ByteArray) :=
  Decoder.run (many DrawPins.quintic (bs.size/40)) bs

theorem read_values (xs : Array GoldilocksExt5) :
    readValues? (valuesBytes xs) = some xs := by
  have read := many_encMany DrawPins.read_scalar (xs := xs) (fun _ _ => trivial)
    (n := (valuesBytes xs).size/40) (by rw [values_size];omega) []
  have raw : (valuesBytes xs).data.toList = encMany DrawPins.scalar xs :=
    DrawLabel.list_map _ _ _ (fun x _ => DrawPins.scalar_bytes x)
  rw [readValues?,Decoder.run,raw]
  exact runList_of read

theorem valuesBytes_injective : Function.Injective valuesBytes := by
  intro xs ys same
  have eq := congrArg readValues? same
  rw [read_values,read_values] at eq
  exact Option.some.inj eq

end Decode

noncomputable section

variable (f : Frame)

abbrev T := WireHash.transcriptPart f.H

def before := (Physical.challenger (T f)).observeAll f.state (f.values.toList.map .ext)

def key (d : Digest64) : Physical.Key := .absorb 6 d (valuesBytes f.values)

def count := tensorNumChallenges (maxWidth f.shape) +
  tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape)

def sched := TensorSchedule.sample (Physical.challenger (T f)) (before f)
  (maxWidth f.shape) (maxOpeningsPerHeight f.params.logBlowup f.shape)

theorem draws_eq : f.draws.schedule = (sched f).1 := rfl

theorem last_eq : Tail.last f =
    commitPhase (Physical.challenger (T f)) f.params.commitPowBits f.π.openingProof.commitPhaseCommits
      f.π.openingProof.commitPowWitnesses f.arities.length (sched f).2 := rfl

theorem payload_size (d : Digest64) :
    (Physical.payload (key f d)).size = 72 + 40*f.values.size := by
  rw [key,Physical.absorb_size,values_size]

variable {f} {d : Digest64}

theorem values_full (values : 0 < f.values.size) : (valuesBytes f.values).size ≠ 0 := by
  rw [values_size]
  omega

theorem before_phase (phase : Phase (T f) f.state 5 d ByteArray.empty) (safe : ¬ Aborted (T f)) :
    Phase (T f) (before f) 5 d (valuesBytes f.values) :=
  phase.observe safe _

theorem absorb_key (phase : Phase (T f) f.state 5 d ByteArray.empty) (safe : ¬ Aborted (T f)) :
    Physical.absorbKey (before f).inner = key f d :=
  (before_phase phase safe).absorb

theorem fresh (phase : Phase (T f) f.state 5 d ByteArray.empty) (safe : ¬ Aborted (T f))
    (values : 0 < f.values.size) :
    Physical.Cursor (T f) 6 (T f (key f d)) 0 0 ((Physical.flush (before f).inner).run (T f)) :=
  (before_phase phase safe).cursor (values_full values)

theorem after_tensor (phase : Phase (T f) f.state 5 d ByteArray.empty) (safe : ¬ Aborted (T f))
    (values : 0 < f.values.size) (draws : 0 < count f) :
    Phase (T f) (sched f).2 6 (T f (key f d)) ByteArray.empty :=
  tensor_state (W := maxWidth f.shape)
    (M := maxOpeningsPerHeight f.params.logBlowup f.shape)
    (before_phase phase safe) safe (values_full values) draws

end

end Cryptix.CertiAkita.V7.RecoverTensor
