import CryptixProofs.CertiAkita.V7DrawLabelRead

/-!
# The first v7 absorption determines the complete one-shard preamble

The authenticated key, batch bounds and independently fixed claims
are parameters. Recovery works even for different claim arrays and
extra messages within the bounds. No injectivity of any digest is used.
The two proof bodies after the preamble need not agree.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

open Cryptix.CertiWHIR.Hop3Air
open V7Duplex (Attempt)
open Physical (Hash firstPending nextKey payload)

variable {sys : Sys} {b : BatchBounds} {vk : Digest64}
    {cs cs' : Array (Array Goldilocks)} {a a' : Attempt}


/-- The generic inversion requires only the representability and
shape bounds. The hash oracle is arbitrary. -/
theorem from_small (H : Hash) (vk : Digest64) (a : Attempt)
    (small : Admissible.boundsMax sys b < Goldilocks.order)
    (valid : PreOk sys b.toBounds a.batch.preamble) (one : a.batch.preamble.headers.size = 1) :
    readKey? sys vk (nextKey H sys vk a) = some a.batch.preamble :=
  read_pending vk (of_pre small valid one)

theorem from_pre_ok (H : Hash) (vk : Digest64) (a : Attempt)
    (key : FixedKey.check sys b = true) (valid : PreOk sys b.toBounds a.batch.preamble)
    (one : a.batch.preamble.headers.size = 1) :
    readKey? sys vk (nextKey H sys vk a) = some a.batch.preamble :=
  from_small H vk a ((FixedKey.check_iff ..).mp key).2.2 valid one

theorem from_payload (H : Hash) (vk : Digest64) (a : Attempt)
    (key : FixedKey.check sys b = true) (valid : PreOk sys b.toBounds a.batch.preamble)
    (one : a.batch.preamble.headers.size = 1) :
    readPayload? sys vk (H (Physical.initKey (v7BatchSeedBytes 0 sys.fri)))
      (payload (nextKey H sys vk a)) = some a.batch.preamble :=
  read_payload vk _ (of_pre ((FixedKey.check_iff ..).mp key).2.2 valid one)

theorem key_iff (H : Hash) (vk : Digest64) (key : FixedKey.check sys b = true)
    (left : PreOk sys b.toBounds a.batch.preamble) (one : a.batch.preamble.headers.size = 1)
    (right : PreOk sys b.toBounds a'.batch.preamble) (one' : a'.batch.preamble.headers.size = 1) :
    nextKey H sys vk a = nextKey H sys vk a' ↔ a.batch.preamble = a'.batch.preamble := by
  constructor
  · intro h
    have first := from_pre_ok H vk a key left one
    rw [h,from_pre_ok H vk a' key right one'] at first
    exact Option.some.inj first.symm
  · intro eq
    unfold nextKey firstPending
    rw [eq]

theorem initialized_iff (H : Hash) (vk : Digest64) (key : FixedKey.check sys b = true)
    (left : PreOk sys b.toBounds a.batch.preamble) (one : a.batch.preamble.headers.size = 1)
    (right : PreOk sys b.toBounds a'.batch.preamble) (one' : a'.batch.preamble.headers.size = 1) :
    Physical.initialized (nextKey H sys vk a) = Physical.initialized (nextKey H sys vk a') ↔
      a.batch.preamble = a'.batch.preamble :=
  Physical.initialized_injective.eq_iff.trans (key_iff H vk key left one right one')

/-- Read the header shape constraints from the checked batch itself,
at the same degree ceiling used by the capped comparison program. -/
theorem pre_ok (receipt : Profile.Receipt sys b vk cs a) :
    PreOk (Profile.capped sys) b.toBounds a.batch.preamble := by
  have accepted := (Profile.receipt_iff ..).mpr receipt
  simp only [Profile.verify,verifyBatchV7Core,Bool.and_eq_true] at accepted
  have verified := accepted.2.2
  have ok := Admissible.batchCoveredOk_sound receipt.preamble
  refine ⟨ok.shards,?_,ok.messages,ok.message_len⟩
  intro h mem
  obtain ⟨n,words⟩ := ok.claims h mem
  obtain ⟨i,front,rfl⟩ := Array.mem_iff_getElem.mp mem
  have back := front.trans_eq (V7Degree.lengths verified).2
  obtain ⟨shape,active,logs⟩ := V7Degree.matched verified front back
  have ready := headerOk_of_shapeOkS (Profile.capped sys) b.toBounds shape n words
  exact ⟨(congrArg Array.size active).trans ready.active,
    (congrArg Array.size logs).trans (ready.logDegrees.trans
    (congrArg (fun xs => (activeIndices xs).length) active.symm)),
    fun j => by rw [logs];exact ready.logDegree_le j,n,words⟩

theorem ready (receipt : Profile.Receipt sys b vk cs a)
    (key : FixedKey.check (Profile.capped sys) b = true) :
    Ready (Profile.capped sys) a.batch.preamble :=
  of_pre ((FixedKey.check_iff ..).mp key).2.2 (pre_ok receipt) receipt.one

theorem recover_pending (receipt : Profile.Receipt sys b vk cs a)
    (key : FixedKey.check (Profile.capped sys) b = true) :
    read? (Profile.capped sys) vk (firstPending (Profile.capped sys) vk a) =
      some a.batch.preamble :=
  read_pending vk (ready receipt key)

theorem recover_key (H : Hash) (receipt : Profile.Receipt sys b vk cs a)
    (key : FixedKey.check (Profile.capped sys) b = true) :
    readKey? (Profile.capped sys) vk (nextKey H (Profile.capped sys) vk a) =
      some a.batch.preamble :=
  recover_pending receipt key

theorem recover_payload (H : Hash) (receipt : Profile.Receipt sys b vk cs a)
    (key : FixedKey.check (Profile.capped sys) b = true) :
    readPayload? (Profile.capped sys) vk (H (Physical.initKey (v7BatchSeedBytes 0 sys.fri)))
      (payload (nextKey H (Profile.capped sys) vk a)) = some a.batch.preamble :=
  read_payload vk _ (ready receipt key)

theorem pending_iff (left : Profile.Receipt sys b vk cs a)
    (right : Profile.Receipt sys b vk cs' a') (key : FixedKey.check (Profile.capped sys) b = true) :
    firstPending (Profile.capped sys) vk a = firstPending (Profile.capped sys) vk a' ↔
      a.batch.preamble = a'.batch.preamble := by
  constructor
  · exact pending_inj (ready left key) (ready right key)
  · exact congrArg (pending (Profile.capped sys) vk)

theorem nextKey_iff (H : Hash) (left : Profile.Receipt sys b vk cs a)
    (right : Profile.Receipt sys b vk cs' a') (key : FixedKey.check (Profile.capped sys) b = true) :
    nextKey H (Profile.capped sys) vk a = nextKey H (Profile.capped sys) vk a' ↔
      a.batch.preamble = a'.batch.preamble := by
  rw [nextKey,nextKey,Physical.Key.absorb.injEq,eq_self,eq_self,true_and,true_and]
  exact pending_iff left right key

theorem payload_iff (H : Hash) (left : Profile.Receipt sys b vk cs a)
    (right : Profile.Receipt sys b vk cs' a') (key : FixedKey.check (Profile.capped sys) b = true) :
    payload (nextKey H (Profile.capped sys) vk a) =
      payload (nextKey H (Profile.capped sys) vk a') ↔ a.batch.preamble = a'.batch.preamble := by
  rw [nextKey,nextKey,payload,payload,absorbMsg,absorbMsg,ByteArray.append_right_inj]
  exact pending_iff left right key

end Cryptix.CertiAkita.V7.DrawLabel
