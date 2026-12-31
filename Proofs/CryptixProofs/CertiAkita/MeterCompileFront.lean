import CryptixProofs.CertiAkita.MeterCompilePublic
import CryptixProofs.CertiAkita.MeterCompileTestBytes

/-!
# Exact outer predicate of the pinned APQ2 extractor

For this table the setup pin fixes the required commitment. Comparing
its serialized bytes excludes noncanonical field encodings as well.
Every 64-byte claim is a digest. The checks therefore leave those
bytes and the inner packet unrestricted.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile

theorem cut {n l r : ℕ} {out : Packet.Wires n (l+r)} {m : Word n} {b : ByteArray}
    (emits : Packet.Emits out m b) (full : l ≤ b.size) :
    ∃ a c : ByteArray, a.size = l ∧ b.size = l + c.size ∧
      Packet.Emits (left out) m a ∧ Packet.Emits (right out) m c := by
  have eq : b.extract 0 l ++ b.extract l b.size = b := by
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
      ByteArray.extract_zero_max_size]
  have len : (b.extract 0 l).size = l := by
    rw [ByteArray.size_extract,Nat.min_eq_left full,Nat.sub_zero]
  refine ⟨_,_,len,?_,(split_iff out m len (b.extract l b.size)).mp (by rwa [eq])⟩
  exact (congrArg ByteArray.size eq).symm.trans (by rw [ByteArray.size_append,len])

namespace APQ2.Front

open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)

variable {n : ℕ} (out : Packet.Wires n cap)

def tag := left (l := 4) (r := 99995) out
def rest := right (l := 4) (r := 99995) out
def claim := left (l := 64) (r := 99931) (rest out)
def tailBytes := right (l := 64) (r := 99931) (rest out)
def commitment := left (l := 256) (r := 99675) (tailBytes out)
def payload := right (l := 256) (r := 99675) (tailBytes out)

def labels :=
  checks (tag out) Public.header ++ checks (commitment out) (Fp128.encode Example.commitment)

def Pass (s : FirstFold.Setup) (bs : ByteArray) : Prop :=
  ∃ st b, Public.parse? bs = some (st,b) ∧ Public.matchesTable s PublicFixture.table st

attribute [local irreducible] Fp128.commit Fp128.encode Example.commitment
  Example.pin? Public.parse? Public.header Digest64.toBytes

variable {out} {m : Word n} {bs : ByteArray} {s : FirstFold.Setup}

theorem digest {c : ByteArray} (length : c.size = 64) : ∃ d : Digest64, d.toBytes = c := by
  have someDigest : ∃ d, Digest64.ofBytes? c = some d := by
    unfold Digest64.ofBytes?
    rw [ite_eq_left length]
    exact ⟨_,rfl⟩
  obtain ⟨d,h⟩ := someDigest
  exact ⟨d,Digest64.toBytes_ofBytes? h⟩

theorem split (emits : Packet.Emits out m bs) (full : 324 ≤ bs.size) :
    ∃ a c d b : ByteArray, a.size = 4 ∧ c.size = 64 ∧ d.size = 256 ∧
      Packet.Emits (tag out) m a ∧ Packet.Emits (claim out) m c ∧
      Packet.Emits (commitment out) m d ∧ Packet.Emits (payload out) m b := by
  obtain ⟨a,b,ha,lb,tagA,tailA⟩ := cut (l := 4) (r := 99995) emits (by omega)
  obtain ⟨c,e,hc,le,claimC,tailC⟩ := cut (l := 64) (r := 99931) tailA (by omega)
  obtain ⟨d,f,hd,_,commitD,body⟩ := cut (l := 256) (r := 99675) tailC (by omega)
  exact ⟨a,c,d,f,ha,hc,hd,tagA,claimC,commitD,body⟩

theorem matches_iff (pin : Example.pin? = some s) (st : Public.Statement) :
    Public.matchesTable s PublicFixture.table st ↔ st.cm = Example.commitment := by
  change st.cm = Fp128.commit s (grid Example.rows) ↔ _
  rw [((Example.pin_iff s).mp pin).2]

theorem fields_iff (pin : Example.pin? = some s) (emits : Packet.Emits out m bs) :
    Pass s bs ↔ 324 ≤ bs.size ∧ Packet.Emits (tag out) m Public.header ∧
      Packet.Emits (commitment out) m (Fp128.encode Example.commitment) := by
  constructor
  · rintro ⟨st,b,read,same⟩
    obtain ⟨head,_,cm,_⟩ := (parse_iff emits st b).mp read
    have eq := ((Public.parse_iff ..).mp read).2
    rw [(matches_iff pin st).mp same] at cm
    exact ⟨by rw [←eq,Public.encoded_size];omega,head,cm⟩
  · rintro ⟨full,head,cm⟩
    obtain ⟨_,c,_,b,_,len,_,_,claimC,_,payloadB⟩ := split emits full
    obtain ⟨d,h⟩ := digest len
    refine ⟨⟨d,Example.commitment⟩,b,(parse_iff emits _ _).mpr ?_,(matches_iff pin _).mpr rfl⟩
    exact ⟨head,h.symm ▸ claimC,cm,payloadB⟩

theorem checks_iff_pass (pin : Example.pin? = some s) (emits : Packet.Emits out m bs) :
    (m (out (323,0)) = true ∧ Test.agree m (labels out)) ↔ Pass s bs := by
  rw [Packet.present out m bs emits,fields_iff pin emits,labels,split_checks]
  change 324 ≤ bs.size ∧ _ ↔ 324 ≤ bs.size ∧ _
  refine and_congr_right fun full => ?_
  obtain ⟨a,c,d,b,ha,_,hd,tagA,_,cmD,_⟩ := split emits full
  exact and_congr (checks_iff Public.header_size fun i =>
    (Packet.present _ _ _ tagA i).mpr (i.isLt.trans_eq ha.symm))
    (checks_iff (Fp128.encode_size _) fun i =>
      (Packet.present _ _ _ cmD i).mpr (i.isLt.trans_eq hd.symm))

end APQ2.Front
end Cryptix.CertiAkita.Meter.Compile
