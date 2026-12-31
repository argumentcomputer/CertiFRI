import CryptixProofs.CertiAkita.V7RecoverTensorFrame

/-!
# Recover the two tensor vectors from one counter stream

The pure reader takes only the shape, FRI parameters and round-six
responses. The first vector of draws uses a variable rejection stride.
The second starts at the next unread word. Both weight arrays are
calculated by the executable verifier's own tensor weights routine.
The reader needs at most forty counter responses per requested field.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open PcsStep (Frame)

abbrev Stream := UInt64 → Digest64

def tape (v : Stream) (n : ℕ) : V7Sample.Tape n :=
  fun i => (digest64Words (v (i.val/8).toUInt64)).getD (i.val%8) 0

def project? (p : FriParams) (shape : ClaimShape) (v : Stream) :
    Option (TensorSchedule GoldilocksExt5) := do
  let W := maxWidth shape
  let M := maxOpeningsPerHeight p.logBlowup shape
  let c := tensorNumChallenges W
  let o := tensorNumChallenges M
  let split := fields (0+320*o) c (tape v (0+320*o+320*c))
  let col ← split.1
  let opn ← (fields 0 o split.2).1
  return ⟨col.toArray,opn.toArray,tensorWeights col.toArray W,tensorWeights opn.toArray M⟩

/-- Total version for callers that require a function on every stream.
The fallback is excluded by `schedule_some` on a live execution. -/
def project (p : FriParams) (shape : ClaimShape) (v : Stream) :=
  (project? p shape v).getD ⟨#[],#[],#[],#[]⟩

def stream (f : Frame) (d : Digest64) : Stream :=
  fun i => T f (.squeeze 6 (T f (key f d)) i)

variable {f g : Frame} {d e : Digest64}

theorem input_eq (phase : Phase (T f) f.state 5 d ByteArray.empty) (safe : ¬ Aborted (T f))
    (values : 0 < f.values.size) (n : ℕ) :
    Physical.input (T f) n (before f).inner = tape (stream f d) n := by
  funext i
  rw [Physical.input,←Physical.raw_flush (T f) i.val,(fresh phase safe values).word_eq,
    Physical.chunk,Nat.zero_add,UInt64.zero_add]
  rfl

theorem schedule_some (phase : Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Aborted (T f)) (values : 0 < f.values.size) :
    project? f.params f.shape (stream f d) = some f.draws.schedule := by
  let c := tensorNumChallenges (maxWidth f.shape)
  let o := tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape)
  have entered := (before_phase phase safe).reached
  have cols := fields_eq safe entered (0+320*o) c
  have openings := fields_eq safe (entered.fields c) 0 o
  rw [draws_eq]
  dsimp only [project?]
  rw [←input_eq phase safe values,cols]
  dsimp only
  rw [openings]
  rfl

theorem schedule_eq (phase : Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Aborted (T f)) (values : 0 < f.values.size) :
    f.draws.schedule = project f.params f.shape (stream f d) := by
  rw [project,schedule_some phase safe values,Option.getD_some]

theorem tape_congr {u v : Stream} {n m : ℕ}
    (same : ∀ j : ℕ, j < m → u j.toUInt64 = v j.toUInt64) (fit : n ≤ 8*m) :
    tape u n = tape v n := by
  funext i
  rw [tape,tape,same (i.val/8) (by omega)]

theorem project_congr (p : FriParams) (shape : ClaimShape) {u v : Stream}
    (same : ∀ j : ℕ, j < 40 * (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape)) →
        u j.toUInt64 = v j.toUInt64) :
    project? p shape u = project? p shape v := by
  let c := tensorNumChallenges (maxWidth shape)
  let o := tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape)
  have eq := tape_congr (n := 0+320*o+320*c) same (by unfold c o;omega)
  dsimp only [project?]
  rw [eq]

theorem schedule_prefix (left : Phase (T f) f.state 5 d ByteArray.empty)
    (right : Phase (T g) g.state 5 e ByteArray.empty)
    (safe : ¬ Aborted (T f)) (safe' : ¬ Aborted (T g))
    (values : 0 < f.values.size) (values' : 0 < g.values.size)
    (shape : f.shape = g.shape) (params : f.params = g.params)
    (same : ∀ j : ℕ, j < 40 * count f →
      stream f d j.toUInt64 = stream g e j.toUInt64) :
    f.draws.schedule = g.draws.schedule := by
  have eq := project_congr f.params f.shape same
  rw [schedule_some left safe values,shape,params,schedule_some right safe' values'] at eq
  exact Option.some.inj eq

theorem schedule_congr (left : Phase (T f) f.state 5 d ByteArray.empty)
    (right : Phase (T g) g.state 5 e ByteArray.empty)
    (safe : ¬ Aborted (T f)) (safe' : ¬ Aborted (T g))
    (values : 0 < f.values.size) (values' : 0 < g.values.size)
    (shape : f.shape = g.shape) (params : f.params = g.params)
    (digest : T f (key f d) = T g (key g e))
    (same : ∀ j, T f (.squeeze 6 (T f (key f d)) j) = T g (.squeeze 6 (T f (key f d)) j)) :
    f.draws.schedule = g.draws.schedule := by
  apply schedule_prefix left right safe safe' values values' shape params
  intro j _
  rw [stream,stream,←digest,same]

end Cryptix.CertiAkita.V7.RecoverTensor
