import Cryptix.CertiAkita.Fp128Opening
import Cryptix.CertiAkita.Fp128Wire
import Cryptix.CertiAkita.Fp128Challenges
import Cryptix.CertiAkita.Spongefish

/-!
# First fold of the pinned standalone fp128_dense transcript

The descriptor fixes the 14-variable quickstart, including the schedule,
grinding table and opening layout digests. The commitment, evaluation
point, value and proof are inputs. A checkpoint only covers the prefix
through the first work check and the first eight ring challenges.
-/

namespace Cryptix.CertiAkita.Fp128

def rowDigest := le 32 0xd1d8f789fa6bf4c14ef82329ca0e98348796b80e76612118412702a0a94b1a61

private def words (xs : List Nat) : ByteArray :=
  xs.foldl (fun bs x => bs ++ le 8 x) .empty

/-- The modulus is a big-endian 32-byte integer. The other integer
fields in this descriptor use little-endian words. -/
def descriptor : ByteArray :=
  let schedule := le 32 0x6d86775d941f9cdae10e0a9ad94c9c40bb6aaf6e36c0322cd50d1c2bfc87c7ee
  let grinding := le 32 0x843599e5847dd93ce8c34fd586b63ab757d31e2ea624afd7de4ee8a4b477947b
  let layout := le 32 0x8411bfc72a50d7fcd41607f204794d7b6a97deee7970c5364c97433e4687345d
  le 8 6 ++ ByteArray.mk (le 32 q).data.reverse ++ words [1,1,3,128,0,2,4] ++
    Sha3.sha3_256 (ByteArray.mk #[1] ++ seed) ++ le 8 0 ++ rowDigest ++ schedule ++
    grinding ++ words [1,1,14,1,1,0] ++ layout

def bindStatement (cm : Vector F 16) (r : RootPoint) (v : F) : Spongefish.State :=
  let s := Spongefish.init "akita/book/quickstart/v1".toUTF8
  let tag := "akita-pcs/transcript/v8/sha3".toUTF8 ++ le 4 0
  let coords := r.coords.foldl (fun bs x => bs ++ le 16 x.val) ByteArray.empty
  Spongefish.absorb s (tag ++ Spongefish.bytesMsg descriptor ++ groupDigest cm ++
    coords ++ le 16 v.val)

structure RootDraw where
  nextOffset : Nat
  bytes : ByteArray
  state : Spongefish.State

/-- Check the canonical H₂ fields and the two nonce encodings. Absorb
each nonce as an eight-byte word and consume eight check bytes before
squeezing the contiguous challenge tape. Preserve the next cursor. -/
def rootDraw? (cm : Vector F 16) (r : RootPoint) (v : F) (proof : ByteArray) :
    Option RootDraw := do
  let h₂ ← Wire.readFrame proof 0 (.fields 16)
  let (fold, off) ← Wire.readNonce proof h₂.stop 12
  let (work, next) ← Wire.readNonce proof off 10
  let s := Spongefish.absorb (bindStatement cm r v)
    (proof.extract 0 h₂.stop ++ le 8 fold ++ le 8 work)
  let check := Spongefish.squeeze s 8
  let first ← check.1[0]?
  if first.toNat % 8 != 0 then return ← none
  let tape := Spongefish.squeeze check.2 128
  return ⟨next, tape.1, tape.2⟩

/-- Every returned checkpoint uses the two bounded nonces read from this
proof and satisfies the work predicate on this public statement. Both the
challenge bytes and the continuation state come from that same squeeze. -/
theorem rootDraw_valid {cm : Vector F 16} {r : RootPoint} {v : F} {proof : ByteArray}
    {d : RootDraw} (h : rootDraw? cm r v proof = some d) :
    ∃ h₂ fold off work first,
      Wire.readFrame proof 0 (.fields 16) = some h₂ ∧
      Wire.readNonce proof h₂.stop 12 = some (fold, off) ∧ fold < 2^12 ∧
      Wire.readNonce proof off 10 = some (work, d.nextOffset) ∧ work < 2^10 ∧
      let s := Spongefish.absorb (bindStatement cm r v)
        (proof.extract 0 h₂.stop ++ le 8 fold ++ le 8 work)
      let check := Spongefish.squeeze s 8
      check.1[0]? = some first ∧ first.toNat % 8 = 0 ∧
      let tape := Spongefish.squeeze check.2 128
      d.bytes = tape.1 ∧ d.state = tape.2 := by
  unfold rootDraw? at h
  obtain ⟨h₂, hh, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨fold, off⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨work, next⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨first, he, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨h₂, fold, off, work, first, hh, hf, Wire.readNonce_fits _ _ _ _ _ hf, ?_⟩
  dsimp only
  dsimp only at h
  generalize Spongefish.squeeze _ 8 = check at h he ⊢
  generalize Spongefish.squeeze _ 128 = tape at h ⊢
  split at h <;> try contradiction
  next ok =>
    cases h
    exact ⟨hw, Wire.readNonce_fits _ _ _ _ _ hw, he, by simpa using ok, rfl, rfl⟩

def rootChallenges? (cm : Vector F 16) (r : RootPoint) (v : F) (proof : ByteArray) :
    Option (Vector (Vector F 64) 8) := do
  let checkpoint ← rootDraw? cm r v proof
  challenges? checkpoint.bytes

theorem rootChallenges_valid {cm : Vector F 16} {r : RootPoint} {v : F} {proof : ByteArray}
    {cs : Vector (Vector F 64) 8} (h : rootChallenges? cm r v proof = some cs) :
    ∃ d, rootDraw? cm r v proof = some d ∧ d.bytes.size = 128 ∧
      ∀ i : Fin 8, Sparse.Valid (cs.get i) ∧
        Sparse.encodeCandidate (cs.get i) = Sparse.word d.bytes (16*i.val) 16 := by
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.mp h
  change challenges? d.bytes = some cs at hc
  exact ⟨d, hd, (challenges_size _).mp (by rw [hc]; rfl),
    fun i => ⟨challenges_valid hc i, challenges_roundtrip hc i⟩⟩

end Cryptix.CertiAkita.Fp128
