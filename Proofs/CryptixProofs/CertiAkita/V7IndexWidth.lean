import CryptixProofs.CertiAkita.V7Index

/-!
# Width of the full finite sponge address

Every representable address is charged, including adversarial queries
outside the verifier's honest single-digest chunks. Even unrestricted
register layouts must distinguish all contents of a maximum-length
chunk of digests and the separate state digest. These are logical
port sizes, not bytes transmitted by the verifier.
-/

namespace Cryptix.CertiAkita.V7.Index

open Meter (Word)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.Exec.Stark (maxWidthBound)

variable (sys : System5) (b : BatchBounds)

/-- Number of scalar lanes for the complete reply at a logical address. -/
theorem lanes : Pool.length sys.fri = 1281 + (sys.fri.numQueries + 8)/8 := by
  unfold Pool.length Tape.lanes Tape.groups
  omega

theorem steps : Sponge.steps b = b.shards + 75 := by
  change 0 + (b.shards + 1 + 1) + 73 = b.shards + 75
  omega

def chunkCount (b : BatchBounds) (circuits maxWidth finalLog : ℕ) :=
  (1 + 7 * circuits) + 1 +
  (1 + b.shards * (2 * circuits + 3 + b.claims * (1+b.len))) +
  (1 + b.messages * (2+b.len)) +
  b.shards * (circuits * (2 * maxWidth)) + (3 + circuits) +
  (9 * circuits * maxWidth) + (34 + 2^finalLog)

theorem chunks : Sponge.chunks sys b =
    chunkCount b sys.circuits.size (maxWidthBound sys 5) sys.fri.logFinalPolyLen := rfl

theorem rows : Sponge.rows sys =
    max (sys.circuits.size * maxWidthBound sys 5) (2 ^ max 1 sys.fri.maxLogArity * 5) := rfl

theorem width_eq :
    width sys b = register (1281 + (sys.fri.numQueries + 8)/8) (b.shards+75)
      (chunkCount b sys.circuits.size (maxWidthBound sys 5) sys.fri.logFinalPolyLen)
      (max (sys.circuits.size * maxWidthBound sys 5) (2 ^ max 1 sys.fri.maxLogArity * 5)) := by
  rw [width,lanes,steps,chunks,rows]

def allDigests (ds : Fin (Sponge.chunks sys b + 1) → Digest64) : Checked.Index sys b :=
  (⟨.chal 0 (ds 0) (.squeeze (List.ofFn fun i : Fin (Sponge.chunks sys b) =>
    .digest (ds i.succ))),⟨by rw [steps];omega,List.length_ofFn.le⟩⟩,0)

theorem allDigests_inj : Function.Injective (allDigests sys b) := by
  intro a d eq
  have h := congrArg (fun p => p.1.val) eq
  dsimp only [allDigests] at h
  injection h with _ state packet
  injection packet with body
  have same := List.ofFn_injective body
  funext i
  cases i using Fin.cases with
  | zero => exact state
  | succ i => exact Observation.digest.inj (congrFun same i)

/-- Lower bound independent of any serialization choices. -/
theorem lower_bound {n : ℕ} (port : Checked.Index sys b ↪ Word n) :
    512 * (Sponge.chunks sys b + 1) ≤ n := by
  have h := Fintype.card_le_of_injective (port ∘ allDigests sys b)
    (port.injective.comp (allDigests_inj sys b))
  rw [Fintype.card_fun,Fintype.card_fin,card_digest64,←pow_mul,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- A one-shard profile used for the dynamic system size calculation. -/
def dynamicBounds : BatchBounds := ⟨1,1,0,18,2^30,2^29⟩

variable (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (nq : sys.fri.numQueries = 187) (arity : sys.fri.maxLogArity ≤ 4)
    (lfp : sys.fri.logFinalPolyLen = 8)

include nc nw lfp in
theorem dynamic_chunks : Sponge.chunks sys dynamicBounds = 862987 := by
  rw [chunks,nc,nw,lfp]
  rfl

include nc nw arity in
theorem dynamic_rows : Sponge.rows sys = 78368 := by
  rw [rows,nc,nw]
  apply max_eq_left
  have small : 2 ^ max 1 sys.fri.maxLogArity ≤ 2^4 :=
    Nat.pow_le_pow_right (by decide) (max_le (by decide) arity)
  omega

include nc nw nq arity lfp in
theorem dynamic_width : width sys dynamicBounds = 443575870 := by
  rw [width,steps,lanes,nq,dynamic_chunks sys nc nw lfp,dynamic_rows sys nc nw arity]
  change register 1305 76 862987 78368 = 443575870
  decide +kernel

include nc nw lfp in
theorem dynamic_min {n : ℕ} (port : Checked.Index sys dynamicBounds ↪ Word n) :
    441849856 ≤ n := by
  have h := lower_bound sys dynamicBounds port
  rwa [dynamic_chunks sys nc nw lfp] at h

include nc nw nq arity lfp in
theorem dynamic_overhead {n : ℕ} (port : Checked.Index sys dynamicBounds ↪ Word n) :
    1000 * width sys dynamicBounds ≤ 1004 * n := by
  rw [dynamic_width sys nc nw nq arity lfp]
  have := dynamic_min sys nc nw lfp port
  omega

end Cryptix.CertiAkita.V7.Index
