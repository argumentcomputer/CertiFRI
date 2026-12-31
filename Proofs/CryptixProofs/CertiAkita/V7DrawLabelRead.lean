import CryptixProofs.CertiAkita.V7DrawLabelLayout

/-!
# Recovering a physical v7 preamble from bytes

The key and system are fixed independently of the incoming bytes.
The first digest is read after the known number of activation words.
The rest is decoded using the same little-endian vector and Goldilocks
readers as the v7 wire format. No part of the STARK proof suffix is
needed. Re-encoding checks the exact message bytes, not their hash.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

def readFlag : Decoder Bool := do
  let x ← u64
  ensure (x ≤ 1)
  return x == 1

private theorem read_flag : Inverts readFlag activeWord (fun _ => True) := by
  intro b _ tail
  cases b <;> simp only [readFlag,activeWord,ite_true,Bool.false_eq_true,ite_false,
    bind_enc u64_inverts (show 1 < 18446744073709551616 by decide),
    bind_enc u64_inverts (show 0 < 18446744073709551616 by decide)] <;> rfl

private theorem read_digest : Inverts Prefix.digest64 Prefix.words (fun _ => True) := by
  intro d _ tail
  simp only [Prefix.digest64,Prefix.words,List.append_assoc,
    bind_enc u64_inverts (UInt64.toNat_lt d.w0),bind_enc u64_inverts (UInt64.toNat_lt d.w1),
    bind_enc u64_inverts (UInt64.toNat_lt d.w2),bind_enc u64_inverts (UInt64.toNat_lt d.w3),
    bind_enc u64_inverts (UInt64.toNat_lt d.w4),bind_enc u64_inverts (UInt64.toNat_lt d.w5),
    bind_enc u64_inverts (UInt64.toNat_lt d.w6),bind_enc u64_inverts (UInt64.toNat_lt d.w7)]
  simp [pure,Decoder.pure,Nat.toUInt64]

def decoder (n : ℕ) : Decoder Pre := do
  let bits ← many readFlag n
  let root ← Prefix.digest64
  let logs ← vec u64
  let cs ← Wire.claims
  let ms ← Wire.messages
  return ⟨#[⟨bits,root,logs,cs⟩],ms⟩

def read? (sys : Sys) (vk : Digest64) (bs : ByteArray) : Option Pre := do
  let fixed := front sys vk
  if bs.extract 0 fixed.size != fixed then return ← none
  let p ← run (decoder sys.circuits.size) (bs.extract fixed.size bs.size)
  if pending sys vk p = bs then return p else none

def readKey? (sys : Sys) (vk : Digest64) : Physical.Key → Option Pre
  | .absorb 1 _ bs => read? sys vk bs
  | _ => none

/-- For a fixed predecessor, check the entire round-one absorption
payload before returning its decoded preamble. -/
def readPayload? (sys : Sys) (vk previous : Digest64) (bs : ByteArray) : Option Pre := do
  let fixed := pushDigest64 (pushU64LE ByteArray.empty 1) previous
  if bs.extract 0 fixed.size != fixed then return ← none
  read? sys vk (bs.extract fixed.size bs.size)

variable {sys : Sys} {h : Header} {ms : BatchMessages}
    {vk : Digest64} {p : Pre} {bs : ByteArray}

private theorem word_bound {i : ℕ} (fit : i < Goldilocks.order) : i < 18446744073709551616 :=
  fit.trans (by decide)

theorem decoder_suffix (ok : Fits sys h ms) (tail : List UInt8) :
    decoder sys.circuits.size (suffix h ms ++ tail) = some (⟨#[h],ms⟩,tail) := by
  have degrees := vec_inverts u64_inverts h.logDegrees
    ⟨word_bound ok.count,fun x hx => word_bound (ok.degrees x hx)⟩
  have publicData := claims_inverts h.claims
    ⟨word_bound ok.claimCount,fun x hx => word_bound (ok.lengths x hx)⟩
  have extra := messages_inverts ms
    ⟨word_bound ok.messageCount,fun x hx => word_bound (ok.arguments x hx)⟩
  rw [decoder,suffix]
  simp only [List.append_assoc,bind_many read_flag (fun _ _ => trivial) ok.active.symm,
    bind_enc read_digest trivial,bind_apply,degrees,publicData,extra]
  rfl

theorem canonical (h : read? sys vk bs = some p) : pending sys vk p = bs := by
  unfold read? at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h;assumption
    · cases h

theorem read_pending (vk : Digest64) (ok : Ready sys p) :
    read? sys vk (pending sys vk p) = some p := by
  obtain ⟨fronts,ms⟩ := p
  obtain ⟨hdr,eq,fit⟩ := ok
  change fronts = #[hdr] at eq
  subst fronts
  have run := run_mk (decoder_suffix fit [])
  have full := layout vk fit
  rw [read?,full]
  simp only [ByteArray.extract_append_eq_left rfl,bne_self_eq_false,
    Bool.false_eq_true,ite_false,ByteArray.extract_append_eq_right rfl ByteArray.size_append,
    run,bind,Option.bind_some,full,ite_true,pure]

theorem read_iff (ok : Ready sys p) : read? sys vk bs = some p ↔ pending sys vk p = bs :=
  ⟨canonical,fun h => h ▸ read_pending vk ok⟩

theorem pending_inj {p q : Pre} (left : Ready sys p) (right : Ready sys q)
    (same : pending sys vk p = pending sys vk q) : p = q :=
  Option.some.inj ((read_pending vk left).symm.trans
    ((congrArg (read? sys vk) same).trans (read_pending vk right)))

theorem read_key (vk previous : Digest64) (ok : Ready sys p) :
    readKey? sys vk (.absorb 1 previous (pending sys vk p)) = some p :=
  read_pending vk ok

theorem key_canonical {k : Physical.Key} (h : readKey? sys vk k = some p) :
    ∃ d, k = .absorb 1 d (pending sys vk p) := by
  unfold readKey? at h
  split at h
  next d data =>
    exact ⟨d,by rw [canonical h]⟩
  · cases h

theorem read_payload (vk previous : Digest64) (ok : Ready sys p) :
    readPayload? sys vk previous (absorbMsg 1 previous (pending sys vk p)) = some p := by
  simp only [readPayload?,absorbMsg,ByteArray.extract_append_eq_left rfl,
    bne_self_eq_false,Bool.false_eq_true,ite_false,
    ByteArray.extract_append_eq_right rfl ByteArray.size_append,read_pending vk ok]

theorem payload_canonical {previous : Digest64} (h : readPayload? sys vk previous bs = some p) :
    absorbMsg 1 previous (pending sys vk p) = bs := by
  unfold readPayload? at h
  dsimp only at h
  split at h
  · cases h
  next pass =>
    have head := bne_eq_false_iff_eq.mp (Bool.eq_false_of_not_eq_true pass)
    rw [absorbMsg,←head,canonical h,ByteArray.extract_append_extract,
      Nat.min_eq_left (Nat.zero_le _),ByteArray.extract_zero_max_size]

end Cryptix.CertiAkita.V7.DrawLabel
