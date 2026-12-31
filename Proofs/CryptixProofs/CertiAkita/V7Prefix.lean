import CryptixProofs.CertiAkita.V7PrefixScan

/-!
# Agreement of the bounded v7 policy with a decoded header

The size of the retained slice is derived from the wire values. It
includes exactly the singleton header and lookup messages. The
argument uses no origin condition on the proof or on the remaining
bytes. Header geometry comes from successful shard verification.
-/

namespace Cryptix.CertiAkita.V7.Prefix

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder

structure Decoded (sys : Profile.Key) (raw : ByteArray) (v : Fields) : Prop where
  count : V7Guard.count raw = true
  width : v.1.active.size = sys.circuits.size
  logs : v.1.logDegrees.size ≤ v.1.active.size
  parsed : ∃ tail, fields raw.data.toList = some (v,tail)

private def headBytes (h : Header) := encU64 1 ++ encU64 h.active.size ++ fixed h
private def startBytes (h : Header) :=
  headBytes h ++ encU64 h.logDegrees.size ++ encMany encU8 h.logDegrees

private theorem head_size (h : Header) : (headBytes h).length = 88 + h.active.size := by
  have hash : (words h.stage1Commit).length = 64 := rfl
  simp only [headBytes,fixed,List.length_append,word_size,hash,
    many_size (enc := flag) (n := 1) (fun _ => rfl)]
  omega

private theorem start_size (h : Header) :
    (startBytes h).length = 96 + h.active.size + h.logDegrees.size := by
  simp only [startBytes,List.length_append,word_size,head_size,
    many_size (enc := encU8) (n := 1) (fun _ => rfl)]
  omega

private theorem drop {a b : List UInt8} {n : Nat} {raw : ByteArray}
    (data : a ++ b = raw.data.toList) (size : a.length = n) :
    raw.data.toList.drop n = b := by
  rw [← data,← size,List.drop_left]

private theorem cover (B : BatchBounds) (v : Fields) :
    Admissible.preambleCoveredOk B ⟨#[v.1],v.2⟩ = true ↔
      0 < B.shards ∧ v.1.claims.size ≤ B.claims ∧
      (∀ c ∈ v.1.claims, c.size ≤ B.len) ∧ v.2.size ≤ B.messages ∧
      ∀ m ∈ v.2, m.args.size ≤ B.len := by
  simp [Admissible.preambleCoveredOk,-Array.all_eq_true,Array.all_eq_true_iff_forall_mem,
    and_assoc,Nat.succ_le_iff]

variable {sys : Profile.Key} {raw : ByteArray} {v : Fields}
  (h : Decoded sys raw v) (B : BatchBounds)

include h

theorem Decoded.stop_iff {stop : Nat} :
    stop? sys B raw = some stop ↔
      Admissible.preambleCoveredOk B ⟨#[v.1],v.2⟩ = true ∧ stop = (pack v).length := by
  obtain ⟨tail,parsed⟩ := h.parsed
  obtain ⟨valid,bytes⟩ := read_fields parsed
  have whole : startBytes v.1 ++ (encClaims v.1.claims ++ (encMessages v.2 ++ tail)) =
      raw.data.toList := by
    rw [← bytes]
    simp only [pack,startBytes,headBytes,List.append_assoc]
  have logs := whole
  rw [startBytes,List.append_assoc,List.append_assoc] at logs
  have active := logs
  rw [headBytes,List.append_assoc,List.append_assoc] at active
  have count := word_at valid.mask (drop active (word_size 1))
  have levels := word_at valid.degrees.1 (drop logs (head_size v.1))
  have cs := drop whole (start_size v.1)
  have ms := drop (a := startBytes v.1 ++ encClaims v.1.claims) (b := encMessages v.2 ++ tail)
    (raw := raw) (by rw [List.append_assoc,whole]) (by rw [List.length_append,start_size])
  have total : (pack v).length =
      96 + v.1.active.size + v.1.logDegrees.size + (encClaims v.1.claims).length +
        (encMessages v.2).length := by
    change (startBytes v.1 ++ encClaims v.1.claims ++ encMessages v.2).length = _
    rw [List.length_append,List.length_append,start_size]
  rw [cover,total]
  by_cases live : 0 < B.shards
  · simp only [stop?,h.count,Bool.true_and,decide_eq_true_eq,
      bind,Option.bind_some,count,ite_eq_left h.width,levels,ite_eq_left h.logs,
      live,true_and]
    change (rowsEnd? raw B.claims B.len 0 (96+v.1.active.size+v.1.logDegrees.size)).bind
      (rowsEnd? raw B.messages B.len 8) = some stop ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨mid,hc,hm⟩
      obtain ⟨num,limits,rfl⟩ := (claims_end valid.claims B cs).mp hc
      obtain ⟨n,sizes,last⟩ := (messages_end valid.messages B ms).mp hm
      exact ⟨⟨num,limits,n,sizes⟩,last⟩
    · rintro ⟨⟨num,limits,n,sizes⟩,last⟩
      exact ⟨_,(claims_end valid.claims B cs).mpr ⟨num,limits,rfl⟩,
        (messages_end valid.messages B ms).mpr ⟨n,sizes,last⟩⟩
  · simp [stop?,h.count,live]

theorem Decoded.slice :
    (pack v).length ≤ raw.size ∧ run fields (raw.extract 0 (pack v).length) = some v := by
  obtain ⟨tail,parsed⟩ := h.parsed
  obtain ⟨valid,bytes⟩ := read_fields parsed
  constructor
  · have len : (pack v).length + tail.length = raw.data.size := by
      rw [← List.length_append,bytes,Array.length_toList]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len)
  · rw [run,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,
      List.drop_zero,Nat.sub_zero,← bytes,List.take_left]
    exact runList_of (read_packed valid [])

theorem Decoded.read_iff {w : Fields} {n : Nat} :
    read? sys B raw = some (w,n) ↔
      Admissible.preambleCoveredOk B ⟨#[v.1],v.2⟩ = true ∧ w = v ∧ n = (pack v).length := by
  obtain ⟨size,value⟩ := h.slice
  unfold read?
  constructor
  · intro result
    obtain ⟨stop,scan,rest⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨covered,rfl⟩ := (h.stop_iff B).mp scan
    simp only [ite_eq_left size,value,bind,Option.bind_some,pure,Option.some.injEq,
      Prod.mk.injEq] at rest
    exact ⟨covered,rest.1.symm,rest.2.symm⟩
  · rintro ⟨covered,rfl,rfl⟩
    rw [(h.stop_iff B).mpr ⟨covered,rfl⟩]
    simp only [ite_eq_left size,value,bind,Option.bind_some,pure]

theorem Decoded.policy_iff :
    check sys B raw = true ↔
      V7Guard.eligible sys raw = true ∧ Profile.prepared sys B = true ∧ policy sys B v = true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Option.any_eq_true,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨w,n⟩,read,passed⟩
    have same := ((h.read_iff B).mp read).2.1
    subst w
    exact passed
  · intro passed
    have covered := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1
    exact ⟨(v,_),(h.read_iff B).mpr ⟨covered,rfl,rfl⟩,passed⟩

end Cryptix.CertiAkita.V7.Prefix
