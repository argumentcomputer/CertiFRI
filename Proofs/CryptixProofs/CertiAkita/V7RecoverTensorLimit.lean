import CryptixProofs.CertiAkita.V7RecoverTensor
import CryptixProofs.CertiAkita.LinkedPath

/-!
# A finite projection of the round-six tensor stream

The 32-slot cap bounds the worst-case prefix at 1280 digests. The
proof concerns dependencies, so an actual sampler may stop earlier.
The extension beyond that prefix is immaterial even for rejection.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open PcsStep (Frame)
open Cryptix.CertiBlake2b.P3Bridge

abbrev Row := Qrom.Chain.Row 1279

def first1280 (v : Stream) : Row := fun i => ofP3Digest (v i.val.toUInt64)

def extend (t : Row) : Stream := fun i =>
  if h : i.toNat < 1280 then toP3Digest (t ⟨i.toNat,h⟩) else default

theorem prefix_at (v : Stream) (i : ℕ) (fit : i < 1280) :
    extend (first1280 v) i.toUInt64 = v i.toUInt64 := by
  have h : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega : i < 2^64)
  rw [extend,dite_eq_left (h.trans_lt fit),first1280]
  simp only [h,toP3Digest_ofP3Digest]

def model (p : FriParams) (shape : ClaimShape) (v : Stream) :
    PcsRbr.TensorChal Fp5Model (maxWidth shape) (maxOpeningsPerHeight p.logBlowup shape) :=
  let t := project p shape v
  (fun i => (t.colChallenges.getD i.val 0).toModel,
   fun i => (t.openChallenges.getD i.val 0).toModel)

variable {f : Frame} {d : Digest64}

theorem short (p : FriParams) (shape : ClaimShape) (v : Stream)
    (fit : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape) ≤ 32) :
    project? p shape (extend (first1280 v)) = project? p shape v :=
  project_congr p shape (fun i hi => prefix_at v i (by omega))

theorem model_eq (phase : Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Aborted (T f)) (values : 0 < f.values.size) :
    f.tensor = model f.params f.shape (stream f d) := by
  unfold Frame.tensor model
  rw [schedule_eq phase safe values]

theorem finite_schedule (phase : Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Aborted (T f)) (values : 0 < f.values.size) (fit : count f ≤ 32) :
    project? f.params f.shape (extend (first1280 (stream f d))) = some f.draws.schedule :=
  (short _ _ _ fit).trans (schedule_some phase safe values)

theorem finite_model (phase : Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Aborted (T f)) (values : 0 < f.values.size) (fit : count f ≤ 32) :
    f.tensor = model f.params f.shape (extend (first1280 (stream f d))) := by
  unfold Frame.tensor model project
  rw [finite_schedule phase safe values fit]
  rfl

end Cryptix.CertiAkita.V7.RecoverTensor
