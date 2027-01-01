import Cryptix.CertiAkita.QuadFold
import CryptixProofs.CertiAkita.QuadRootRun
import CryptixProofs.CertiAkita.QuadLaneSpace

/-!
# From the measured matrix packet to a first-fold challenge seed

The successful shape fixes the point length. The last 256 bytes form
the complete H payload. They follow the scalar whose encoding occupies
the preceding 32 bytes. No untrusted point or session is on the wire.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFold

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Space blake payload put put_size)
open LinkPath (Hash)
open QuadPath (channel)
open QuadRoot (Profile Packet Key Row)
open QuadProduct (encodeRow encodeRow_size)
open QuadField (F K L model)
open WideAir (Public)

def Live (s : Statement) := s.request.point.size = 30 ∨ s.request.point.size = 32

theorem length (s : Statement) :
    (payload s.parts).size = s.request.point.size * 32 + 452 := by
  change (put (put (put (put .empty s.root.toBytes) s.request.bytes)
    (encodeRow s.opening)) (Fp128.le 4 0)).size = _
  rw [put_size,put_size,put_size,put_size,Digest64.toBytes_size,QuadGame.request_size,
    encodeRow_size,Fp128.le_size,ByteArray.size_empty]
  omega

def address (s : Statement) (live : Live s) : Space :=
  ⟨foldTag.toUTF8,payload s.parts,rfl,by
    rw [length]
    unfold Live at live
    omega⟩

theorem seed_blocks (s : Statement) (live : Live s) :
    LinkCoin.Calls.blocks (address s live) = 12 := by
  change ((payload s.parts).size-1)/128+1 = _
  rw [length]
  unfold Live at live
  omega

open scoped Classical

def oracle (H : Hash) (s : Statement) :=
  if live : Live s then toP3Digest (H (address s live)) else seed s

theorem oracle_blake : oracle blake = seed := by
  funext s
  rw [oracle]
  split
  · change toP3Digest (LinkDigest.concrete (foldTag.toUTF8,payload s.parts)) = _
    rw [LinkDigest.concrete_eq]
    exact toP3Digest_ofP3Digest _
  · rfl

def issue (A : WhirHashOracle) (H : Hash) (x : Public) (b : Packet) :=
  issueWith A (QuadRoot.oracle H) (channel H) (oracle H) x b

theorem issue_blake (A : WhirHashOracle) (x : Public) (b : Packet) :
    issue A blake x b = issueWith A QuadRoot.hash QuadWire.concrete seed x b := by
  rw [issue,QuadRoot.oracle_blake,QuadPath.channel_blake,oracle_blake]

variable {A : WhirHashOracle} {H : Hash} {x : Public} {b : Packet}
    {out : Issue} {k : Key} {a : LinkAxis.Axes}

structure Run (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash)
    (out : Issue) (k : Key) (a : LinkAxis.Axes) : Prop where
  cap : b.size < 100000
  image : image b = encodeRow out.opening
  source : QuadRoot.Run A x (base b) H out.air out.checked k a
  live : Live out.statement
  challenge : out.challenge = toP3Digest (H (address out.statement live))

theorem run (ok : issue A H x b = some out) : ∃ k a, Run A x b H out k a := by
  obtain ⟨cap,read,accepted,chal⟩ := (issue_iff ..).mp ok
  obtain ⟨k,a,r⟩ := QuadRoot.run accepted
  have live : Live out.statement := by
    have count := r.link.widths.2.2.2.1
    change out.checked.request.point.size = 30 ∨ out.checked.request.point.size = 32
    rw [count]
    exact r.link.header.selected
  rw [oracle,dite_eq_left live] at chal
  exact ⟨k,a,cap,(QuadRoot.parse_iff ..).mp read,r,live,chal⟩

theorem Run.point (r : Run A x b H out k a) : out.checked.request.point.size = k.profile.nv :=
  r.source.link.widths.2.2.2.1.trans r.source.dimension

private theorem split_tail (w : ByteArray) (n : ℕ) :
    w.extract 0 (w.size-n) ++ w.extract (w.size-n) w.size = w := by
  rw [← ByteArray.extract_eq_extract_append_extract _ (by omega) (by omega),
    ByteArray.extract_zero_size]

attribute [local irreducible] encodeRow QuadField.encode

theorem Run.bytes (r : Run A x b H out k a) :
    b.ctx = k.ctx ∧ b.cm = encodeRow k.row ∧
    b.tail.size = QuadWire.size k.profile.nv + 32 + 256 ∧
    b.tail = ((base b).link.quad ++ QuadField.encode out.checked.request.value) ++
      encodeRow out.opening := by
  obtain ⟨_,ctx,cm,size⟩ := (QuadRoot.key_iff ..).mp r.source.key
  simp only [base] at ctx cm
  have split : (base b).tail ++ QuadFold.image b = b.tail := split_tail _ _
  have sub : (base b).link.quad ++ (base b).link.value = (base b).tail := split_tail _ _
  have isz := congrArg ByteArray.size r.image
  rw [encodeRow_size] at isz
  refine ⟨ctx,cm,?_,?_⟩
  · exact (congrArg ByteArray.size split).symm.trans (by rw [ByteArray.size_append,size,isz])
  · rw [← r.source.link.value,sub,← r.image,split]

end Cryptix.CertiAkita.QuadFold
