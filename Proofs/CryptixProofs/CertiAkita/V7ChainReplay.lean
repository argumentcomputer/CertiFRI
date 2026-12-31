import CryptixProofs.CertiAkita.V7ChainDomain
import CryptixProofs.CertiAkita.V7DrawPins
import CryptixProofs.CertiAkita.LinkedReplay

/-!
# Exact first three parent keys at every accepted physical output

The preamble and pin bytes come from the measured attempt. For the
third parent the second field can be computed from the stored digest
using the fixed round-two counter table. Oversize inputs have a total
fallback in the recording algorithm. Checked attempts cannot use it.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PrefixChain

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom
open PinDraw (World Pre Valid)
open Qrom.Chain (Address Row)
open Physical (Key)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) (a : Sponge.Attempt)

def cap := max (Physical.firstCap (Profile.capped sys) b)
  (72 + 40 * pinnedMsgMax (Profile.capped sys) b.toBounds 5)

def put (i : Phase) (m : ByteArray) (d : Reply) : Parent sys extra :=
  let p := if h : m.size ≤ span sys extra - 72 then (⟨(toP3Digest d,m),h⟩ : PinDraw.Parent sys extra)
    else ⟨(toP3Digest d,ByteArray.empty),by simp⟩
  (i,p)

theorem put_prev (i : Phase) (m : ByteArray) (d : Reply) :
    prev sys extra (put sys extra i m d) = d := by
  unfold prev put
  split <;> exact ofP3Digest_toP3Digest d

theorem put_parent (i : Phase) {m : ByteArray} (small : m.size ≤ span sys extra - 72) (d : Reply) :
    parent sys extra (put sys extra i m d) = .absorb (epoch i) (toP3Digest d) m := by
  rw [put,dite_eq_left small]
  rfl

def first := put sys extra 0 (Physical.firstPending (Profile.capped sys) vk a)
def second := put sys extra 1 (DrawPins.pending a.pinned)

variable (r : UInt64) (G : Side sys extra r) (F : Active sys extra)

/-- The field at a *different* round may be read from the fixed
complement, given the digest supplied by the preceding parent. -/
def prior (t : UInt64) (d : Reply) :=
  OpeningDraw.read (LookupDraw.streamAt (frozen sys extra r outside G) t (toP3Digest d))

theorem prior_eq {t : UInt64} (ne : t ≠ r) (d : Reply) :
    prior sys extra outside r G t d =
    OpeningDraw.read (LookupDraw.streamAt (transcript sys extra r outside G F) t (toP3Digest d)) := by
  unfold prior
  apply congrArg OpeningDraw.read
  funext i
  exact congrArg ofP3Digest (other sys extra r outside G F ne (toP3Digest d) i.val.toUInt64)

def third (r : UInt64) (G : Side sys extra r) (d : Reply) :=
  let x := ((prior sys extra outside r G 2 d).map V7Sample.model.symm).getD 0
  put sys extra 2 (Physical.bytes [.ext x]) d

def steps₂ := [first sys extra vk a,second sys extra a]
def steps₃ (G : Side sys extra 3) := [first sys extra vk a,second sys extra a,third sys extra outside 3 G]

theorem copied₂ : Chain.copied (prev sys extra) (steps₂ sys extra vk a) := by
  intro f mem d
  simp only [steps₂,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> exact put_prev ..

theorem copied₃ (G : Side sys extra 3) : Chain.copied (prev sys extra) (steps₃ sys extra vk outside a G) := by
  intro f mem d
  simp only [steps₃,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact put_prev ..

structure Ready (T : World sys extra) : Prop where
  valid : Valid sys b a.batch.preamble
  live : ¬ Physical.Aborted (WireHash.feed sys extra outside T)
  firstFit : (Physical.firstPending (Profile.capped sys) vk a).size ≤ span sys extra - 72
  secondFit : (DrawPins.pending a.pinned).size ≤ span sys extra - 72
  nonempty : (DrawPins.pending a.pinned).size ≠ 0
  recover : DrawPins.read? (Profile.capped sys) a.batch.preamble (DrawPins.pending a.pinned) =
    some a.pinned

theorem ready (one : b.shards = 1) (covered : Profile.covered sys b a = true)
    (key : FixedKey.check (Profile.capped sys) b = true) (room : cap sys b ≤ span sys extra)
    {T : World sys extra} (safe : ¬ Physical.Aborted (WireHash.feed sys extra outside T))
    (yes : WireHash.execute (Profile.capped sys) vk a
      (WireHash.only (Profile.capped sys) extra outside T) = true) :
    Ready sys extra b vk outside a T := by
  obtain ⟨low,high⟩ := max_le_iff.mp room
  have valid := PinDraw.preamble sys b vk a one covered yes
  obtain ⟨full,fit,read⟩ := DrawPins.sampled one covered key yes
  exact ⟨valid,safe,valid.fits vk extra low,by omega,full,read⟩

end Cryptix.CertiAkita.V7.PrefixChain
