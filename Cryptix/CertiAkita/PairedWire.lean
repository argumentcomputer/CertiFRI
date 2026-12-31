import Cryptix.CertiAkita.PairedFold
import Cryptix.CertiAkita.FirstFoldCanonical

/-!
# Canonical two-response wire format

The two-byte length is little endian and excludes itself. It describes
only the second sparse response. All 52 tags of the first response are
read at the end of the packet.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 OuterGkr
open Fp128.QuadraticResponse (Response Bounded sparseEncode sparseDecode? sparse_iff)

private theorem split (b : ByteArray) (n : Nat) :
    b.extract 0 n ++ b.extract n b.size = b := by
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    ByteArray.extract_zero_max_size]

private theorem length_ok (n : Nat) (lt : n < 65536) (b : ByteArray) :
    lengthOf (lengthCode n ++ b) = n := by
  have h : 1 < (lengthCode n).size := by change 1 < 2;decide
  have h1 : 1 < (lengthCode n ++ b).size := by rw [ByteArray.size_append];omega
  rw [lengthOf, getElem?_pos (lengthCode n ++ b) 0 (Nat.lt_of_succ_lt h1),
    getElem?_pos (lengthCode n ++ b) 1 h1,
    ByteArray.getElem_append_left (Nat.lt_of_succ_lt h), ByteArray.getElem_append_left h]
  change n.toUInt8.toNat + 256 * (n/256).toUInt8.toNat = n
  simp only [UInt8.toNat_ofNat']
  omega

private theorem code_ok (b : ByteArray) (h : 2 ≤ b.size) :
    b.extract 0 2 = lengthCode (lengthOf b) := by
  rw [ByteArray.extract_add_two (i := 0) h, lengthOf, getElem?_pos b 0 (by omega),
    getElem?_pos b 1 (by omega)]
  have eq (x y : UInt8) :
      [x,y].toByteArray = lengthCode (x.toNat + 256*y.toNat) := by
    have h1 : (x.toNat+256*y.toNat).toUInt8 = x := by
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      have := x.toNat_lt
      omega
    have h2 : ((x.toNat+256*y.toNat)/256).toUInt8 = y := by
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      have := x.toNat_lt
      have := y.toNat_lt
      omega
    rw [lengthCode,h1,h2];rfl
  exact eq b[0] b[1]

theorem tail_iff (b : ByteArray) (o : FirstFold.Opening) (z : Response) :
    decodeTail? b = some (o,z) ↔ Bounded o.z ∧ Bounded z ∧ b = tail o z := by
  constructor
  · intro h
    unfold decodeTail? at h
    obtain ⟨z',hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o',ho,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨zo,hfirst⟩ := (FirstFold.decode_iff ..).mp ho
    obtain ⟨zz,hsecond⟩ := (sparse_iff ..).mp hz
    have total := congrArg ByteArray.size hfirst
    have lim := congrArg ByteArray.size hsecond
    simp only [FirstFold.encode,ByteArray.size_append,QuadraticRoot.encode_size,
      ByteArray.size_extract] at total lim
    have len : (sparseEncode z).size = lengthOf b := by omega
    have hd := code_ok b (by omega)
    refine ⟨zo,zz,?_⟩
    simp only [tail]
    rw [len,← hd,hfirst,hsecond,split,split]
  · rintro ⟨zo,zz,e⟩
    have fits : (sparseEncode z).size < 65536 :=
      Nat.lt_of_le_of_lt (QuadraticResponse.sparse_bounds z).2 (by decide)
    have n : 2 = (lengthCode (sparseEncode z).size).size := rfl
    simp only [e,tail,decodeTail?,length_ok _ fits,
      ByteArray.extract_append_eq_right n ByteArray.size_append,
      ByteArray.extract_append_eq_left rfl,(sparse_iff _ z).mpr ⟨zz,rfl⟩,
      bind,Option.bind_some,ByteArray.extract_append_eq_right rfl ByteArray.size_append,
      FirstFold.parse_encode o zo,pure]

def Fits (p : Proof) : Prop :=
  p.pre.size = byteSize 9 ∧ Bounded p.first.z ∧ Bounded p.second ∧ (encode p).size < 100000

theorem decode_iff (b : ByteArray) (p : Proof) :
    decode? b = some p ↔ Fits p ∧ encode p = b := by
  constructor
  · intro h
    unfold decode? at h
    split at h
    · cases h
    next hdr =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hdr
      have he := Decidable.byContradiction hdr.2
      obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨o,z⟩,ht,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨ok,zok,t⟩ := (tail_iff ..).mp ht
      have e := (V2.nonce_iff ..).mp hn
      have len := congrArg ByteArray.size t
      simp only [tail,FirstFold.encode,ByteArray.size_append,QuadraticRoot.encode_size,
        ByteArray.size_extract] at len
      have width : (((b.extract 4 b.size).extract 4 (b.extract 4 b.size).size).extract 0
          (byteSize 9)).size = byteSize 9 := by simp only [ByteArray.size_extract]; omega
      have assembled : encode ⟨n,((b.extract 4 b.size).extract 4 (b.extract 4 b.size).size).extract 0 (byteSize 9),o,z⟩ = b := by
        rw [encode,← he,← e,← t,split,split,split]
      exact ⟨⟨width,ok,zok,by rw [assembled]; exact Nat.lt_of_not_ge hdr.1⟩,assembled⟩
  · rintro ⟨⟨hp,ho,hz,limit⟩,e⟩
    have head : 4 = header.size := by decide +kernel
    have cut := p.nonce.property.symm
    have read : V2.nonce? (p.nonce.val ++ (p.pre ++ tail p.first p.second)) 0 =
        some p.nonce := (V2.nonce_iff ..).mpr (ByteArray.extract_append_eq_left cut)
    have hd : (encode p).extract 0 4 = header := ByteArray.extract_append_eq_left head
    rw [← e,decode?,ite_eq_right (by simp [hd,limit])]
    simp only [encode,ByteArray.extract_append_eq_right head ByteArray.size_append, read,bind,
      Option.bind_some,ByteArray.extract_append_eq_right cut ByteArray.size_append,
      ByteArray.extract_append_eq_left hp.symm,ByteArray.extract_append_eq_right hp.symm
        ByteArray.size_append,(tail_iff ..).mpr ⟨ho,hz,rfl⟩,pure]

end Cryptix.CertiAkita.OuterAir.Paired
