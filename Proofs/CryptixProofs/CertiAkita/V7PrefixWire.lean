import Cryptix.CertiAkita.V7Prefix
import CryptixProofs.CertiAkita.V7Guard

/-!
# Exact bytes consumed by the transparent v7 preamble

The scanner can discard the proof suffix before allocating typed
arrays. To justify the split, first recover every consumed byte and
the sizes of the decoded arrays, then show the decoder can read the
same preamble followed by an arbitrary suffix.
-/

namespace Cryptix.CertiAkita.V7.Prefix

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder

def flag (b : Bool) := [V7Guard.flag b]

def words (d : Digest64) :=
  encU64 d.w0.toNat ++ encU64 d.w1.toNat ++ encU64 d.w2.toNat ++ encU64 d.w3.toNat ++
  encU64 d.w4.toNat ++ encU64 d.w5.toNat ++ encU64 d.w6.toNat ++ encU64 d.w7.toNat

def fixed (h : Header) := encMany flag h.active ++ encU64 1 ++ words h.stage1Commit

def pack (v : Fields) :=
  encU64 1 ++ encU64 v.1.active.size ++ fixed v.1 ++
    encU64 v.1.logDegrees.size ++ encMany encU8 v.1.logDegrees ++
    encClaims v.1.claims ++ encMessages v.2

structure WireOk (v : Fields) : Prop where
  mask : v.1.active.size < 2^64
  degrees : v.1.logDegrees.size < 2^64 ∧ ∀ n ∈ v.1.logDegrees, n < 256
  claims : ClaimsWireOk v.1.claims
  messages : MessagesWireOk v.2

variable {α : Type}

private theorem read_vec {p : Decoder α} {enc : α → List UInt8} (hp : Reads p enc) :
    Reads (vec p) (encVec enc) := by
  intro bs xs tail read
  obtain ⟨n,_,word,items⟩ := bind_eq_some_inv read
  obtain ⟨size,data⟩ := many_reads hp items
  rw [encVec,size,List.append_assoc,data,(u64_reads word).2]

private def Checked (p : Decoder α) (ok : α → Prop) :=
  ∀ {bs x rest}, p bs = some (x,rest) → ok x

private theorem valid_many {p : Decoder α} {ok : α → Prop} (good : Checked p ok)
    {n : Nat} {acc xs : Array α} {bs rest : List UInt8}
    (init : ∀ x ∈ acc, ok x) (read : manyAux p n acc bs = some (xs,rest)) :
    ∀ x ∈ xs, ok x := by
  induction n generalizing bs acc with
  | zero => rw [manyAux] at read; cases read; exact init
  | succ n ih =>
    rw [manyAux] at read
    split at read
    · next x tail h =>
      apply ih _ read
      intro y mem
      rcases Array.mem_push.mp mem with mem | rfl
      · exact init _ mem
      · exact good h
    · cases read

private theorem checked_vec {p : Decoder α} {ok : α → Prop} (good : Checked p ok) :
    Checked (vec p) (fun xs => xs.size < 2^64 ∧ ∀ x ∈ xs, ok x) := by
  intro bs xs tail read
  obtain ⟨n,_,word,items⟩ := bind_eq_some_inv read
  have size : xs.size = n := by simpa using V7Guard.many_count items
  exact ⟨size ▸ (u64_reads word).1,valid_many good (by simp) items⟩

private theorem digest_read : Reads digest64 words := by
  intro bs d tail h
  unfold digest64 at h
  obtain ⟨w₀,_,h₀,h⟩ := bind_eq_some_inv h
  obtain ⟨w₁,_,h₁,h⟩ := bind_eq_some_inv h
  obtain ⟨w₂,_,h₂,h⟩ := bind_eq_some_inv h
  obtain ⟨w₃,_,h₃,h⟩ := bind_eq_some_inv h
  obtain ⟨w₄,_,h₄,h⟩ := bind_eq_some_inv h
  obtain ⟨w₅,_,h₅,h⟩ := bind_eq_some_inv h
  obtain ⟨w₆,_,h₆,h⟩ := bind_eq_some_inv h
  obtain ⟨w₇,_,h₇,h⟩ := bind_eq_some_inv h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  have word {n : Nat} {a b : List UInt8} (r : u64 a = some (n,b)) :
      encU64 n.toUInt64.toNat ++ b = a := by
    rw [UInt64.toNat_ofNat_of_lt' (u64_reads r).1]
    exact (u64_reads r).2
  simp only [words,List.append_assoc,word h₇,word h₆,word h₅,word h₄,
    word h₃,word h₂,word h₁,word h₀]

private theorem guarded {c : Bool} {p : Decoder α} {bs : List UInt8} {r : α × List UInt8}
    (read : (ensure c >>= fun _ => p) bs = some r) : c = true ∧ p bs = some r := by
  obtain ⟨_,_,one,rest⟩ := bind_eq_some_inv read
  obtain ⟨eq,same⟩ := ensure_eq_some_inv one
  exact ⟨eq,by rw [← same];exact rest⟩

private theorem cap_read : Reads cap64 (fun d => encU64 1 ++ words d) := by
  intro bs d tail read
  obtain ⟨n,mid,word,h⟩ := bind_eq_some_inv read
  obtain ⟨eq,h⟩ := guarded h
  rw [List.append_assoc,digest_read h,← beq_iff_eq.mp eq,(u64_reads word).2]

private theorem message_read : Reads batchMessage encBatchMessage := by
  intro bs m tail read
  obtain ⟨a,_,args,h⟩ := bind_eq_some_inv read
  obtain ⟨b,_,val,h⟩ := bind_eq_some_inv h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  exact (List.append_assoc ..).trans
    ((congrArg (_ ++ ·) (felt_reads val)).trans (read_vec felt_reads args))

private theorem fits_felts : Checked (vec felt) (fun a => a.size < 2^64) :=
  fun h => (checked_vec (p := felt) (ok := fun _ => True) (fun _ => trivial) h).1

private theorem fits_message : Checked batchMessage MessageWireOk := by
  intro bs m tail read
  obtain ⟨a,_,args,h⟩ := bind_eq_some_inv read
  obtain ⟨b,_,_,h⟩ := bind_eq_some_inv h
  obtain ⟨rfl,_⟩ := Prod.mk.inj (pure_eq_some_inv h)
  exact fits_felts args

theorem read_fields {bs tail : List UInt8} {v : Fields} (read : fields bs = some (v,tail)) :
    WireOk v ∧ pack v ++ tail = bs := by
  obtain ⟨n,_,count,h⟩ := bind_eq_some_inv read
  obtain ⟨eq,h⟩ := guarded h
  obtain ⟨hdr,_,hh,h⟩ := bind_eq_some_inv h
  obtain ⟨ms,_,hm,h⟩ := bind_eq_some_inv h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  obtain ⟨bits,_,ha,h⟩ := bind_eq_some_inv hh
  obtain ⟨root,_,hr,h⟩ := bind_eq_some_inv h
  obtain ⟨logs,_,hl,h⟩ := bind_eq_some_inv h
  obtain ⟨cs,_,hc,h⟩ := bind_eq_some_inv h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  have act := read_vec (enc := flag) V7Guard.bool_read ha
  have deg := read_vec (enc := encU8) (fun h => (u8_reads h).2) hl
  have cl := read_vec (read_vec felt_reads) hc
  have messages := read_vec message_read hm
  refine ⟨⟨(checked_vec (ok := fun _ => True) (fun _ => trivial) ha).1,
    checked_vec (ok := fun x => x < 256) (fun h => (u8_reads h).1) hl,
    checked_vec fits_felts hc,checked_vec fits_message hm⟩,?_⟩
  have head : encU64 1 ++ _ = bs := (beq_iff_eq.mp eq) ▸ (u64_reads count).2
  simp only [pack,fixed,encVec,List.append_assoc,encClaims,encMessages] at *
  rw [messages,cl,deg,← List.append_assoc (encU64 1) (words root),cap_read hr,act,head]

private theorem flag_back : Inverts Wire.bool flag (fun _ => True) := by
  intro b _ tail
  cases b <;> rfl

private theorem root_back :
    Inverts cap64 (fun d => encU64 1 ++ words d) (fun _ => True) := by
  intro d _ tail
  simp only [cap64,List.append_assoc,bind_enc u64_inverts (show 1 < 18446744073709551616 by decide),
    beq_self_eq_true,ensure_true_bind]
  simp only [digest64,words,List.append_assoc,
    bind_enc u64_inverts (UInt64.toNat_lt d.w0),bind_enc u64_inverts (UInt64.toNat_lt d.w1),
    bind_enc u64_inverts (UInt64.toNat_lt d.w2),bind_enc u64_inverts (UInt64.toNat_lt d.w3),
    bind_enc u64_inverts (UInt64.toNat_lt d.w4),bind_enc u64_inverts (UInt64.toNat_lt d.w5),
    bind_enc u64_inverts (UInt64.toNat_lt d.w6),bind_enc u64_inverts (UInt64.toNat_lt d.w7)]
  simp [pure,Decoder.pure,Nat.toUInt64]

private def encodeHeader (h : Header) :=
  encVec flag h.active ++ ((encU64 1 ++ words h.stage1Commit) ++
    (encVec encU8 h.logDegrees ++ encClaims h.claims))

theorem read_packed {v : Fields} (ok : WireOk v) (tail : List UInt8) :
    fields (pack v ++ tail) = some (v,tail) := by
  have headerEq (rest : List UInt8) : header (encodeHeader v.1 ++ rest) = some (v.1,rest) := by
    have act := vec_inverts flag_back v.1.active ⟨ok.mask,fun _ _ => trivial⟩
    have logs := vec_inverts u8_inverts v.1.logDegrees ok.degrees
    have root := root_back v.1.stage1Commit trivial
    have cl := claims_inverts v.1.claims ok.claims
    rw [header,encodeHeader,List.append_assoc,bind_apply,act]
    simp only [bind_apply]
    rw [List.append_assoc,root,List.append_assoc]
    simp only [logs,cl]
    rfl
  have data : pack v = encU64 1 ++ (encodeHeader v.1 ++ encMessages v.2) := by
    simp only [pack,fixed,encodeHeader,encVec,List.append_assoc]
  rw [fields,data,List.append_assoc,bind_enc u64_inverts (by decide),beq_self_eq_true,
    ensure_true_bind,List.append_assoc,bind_apply,headerEq]
  simp only [bind_apply,messages_inverts _ ok.messages]
  rfl

end Cryptix.CertiAkita.V7.Prefix
