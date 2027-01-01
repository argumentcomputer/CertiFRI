import CryptixProofs.CertiAkita.QuadSuccessorConditional

/-!
# Authentication boundary of the extended packet

An interpretation can depend on all non-range addresses. It supplies
one vector for the transmitted row. Every range and fold equation
reads that same vector. Missing equations and failed interpretation
remain explicit, separate from the random challenge contribution.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open scoped Classical

open Qrom (Prover probability xor)
open Nibble (Tracked View Mark Clear value sample)

open Cryptix.CertiWHIR (blake2bWhirOracle)
open QuadFold (issue base LinkFault Predicted selected)
open QuadRootSplit (roots)

structure Bundle where
  packet : Packet
  extension : ByteArray

def Bundle.run (b : Bundle) (x : WideAir.Public) (H : Hash) :=
  request H x b.packet b.extension

/-- The default for malformed strings is used only to totalize
the choice of verifier program in the probability bound. -/
def Bundle.chosen (b : Bundle) : Header :=
  (parse? b.packet b.extension).getD
    ⟨⟨.empty,.empty,.empty,.empty⟩,.nv30,Vector.replicate 16 0,
      (Fp128.le 104 0),le_size 104 0,by decide +kernel⟩

def vector (ledger : Hash → Register) (H : Hash) (r : Request) :=
  ledger (outside H) r.header.profile r.header.row

def recovered (ledger : Hash → Register) (H : Hash) (r : Request) (k : Key) :=
  unpack k.profile (compact k.profile (vector ledger H r))

structure Evidence (ledger : Hash → Register) (H : Hash) (r : Request) (k : Key) (s : Array F) :
    Prop where
  size : (vector ledger H r).size = length r.header.profile
  payload : commit s r.header.profile (vector ledger H r) = r.header.row
  equations : Equations s k r.issue H (recovered ledger H r k)
  evaluations : ZeroTest r.header.profile (vector ledger H r) r.point

structure Experiment (W : Type) where
  refs : References
  statement : WideAir.Public
  bytes : W → Bundle
  later : W → Hash → Prop
  ledger : Hash → Register

namespace Experiment

variable {W : Type} (g : Experiment W)

def Wrong (w : W) (H : Hash) : Prop :=
  g.later w H ∧ ∃ r, (g.bytes w).run g.statement H = some r ∧
    ¬ QuadGame.Correct (g.refs.policy.source (roots H)) r.issue.air r.issue.checked

def Issued (w : W) (H : Hash) (r : Request) (k : Key) :=
  g.later w H ∧ (g.bytes w).run g.statement H = some r ∧
    (base (g.bytes w).packet).key? = some k

def Unanchored (w : W) (H : Hash) :=
  ∃ r k, g.Issued w H r k ∧ ¬ ∃ s, Anchored g.refs s k r.issue H

def Missing (w : W) (H : Hash) :=
  ∃ r k s, g.Issued w H r k ∧ Anchored g.refs s k r.issue H ∧
    ¬ Evidence g.ledger H r k s

def Disputed (w : W) (H : Hash) :=
  ∃ r k s, g.Issued w H r k ∧ Anchored g.refs s k r.issue H ∧
    Evidence g.ledger H r k s ∧
    commit? s r.header.profile (vector g.ledger H r) = some r.header.row ∧
    Conflict s (g.refs.table H r.issue).cells r.issue H
      (g.refs.path H r.issue k) (recovered g.ledger H r k)

def RangeMiss (w : W) (H : Hash) :=
  FalseZero (g.ledger (outside H)) (g.bytes w).chosen H

def Prior (w : W) (H : Hash) :=
  LinkFault g.refs.policy blake2bWhirOracle g.statement (g.bytes w).packet H ∨
    Predicted g.refs.book (selected blake2bWhirOracle g.statement (g.bytes w).packet H) H

theorem split (w : W) (H : Hash) (bad : g.Wrong w H) :
    ((g.Unanchored w H ∨ g.Missing w H) ∨ g.Disputed w H) ∨
      g.Prior w H ∨ g.RangeMiss w H := by
  obtain ⟨later,r,yes,wrong⟩ := bad
  obtain ⟨parse,issued,sampled⟩ := (request_iff ..).mp yes
  obtain ⟨k,ax,run⟩ := QuadFold.run issued
  have seen : g.Issued w H r k := ⟨later,yes,run.source.key⟩
  by_cases anchor : ∃ s, Anchored g.refs s k r.issue H
  case neg => exact .inl (.inl (.inl ⟨r,k,seen,anchor⟩))
  obtain ⟨s,h⟩ := anchor
  by_cases ev : Evidence g.ledger H r k s
  case neg => exact .inl (.inl (.inr ⟨r,k,s,seen,h,ev⟩))
  by_cases clear : Clear (errors r.header.profile (vector g.ledger H r))
  case neg =>
    right
    right
    rw [RangeMiss,Bundle.chosen,parse,Option.getD_some]
    exact ⟨clear,r.point,sampled,ev.evaluations⟩
  have validRow := (valid_clear ..).mpr ⟨ev.size,clear⟩
  obtain ⟨_,_,l,read,profile⟩ := (parse_iff ..).mp parse
  have same : r.header.profile = k.profile :=
    profile.trans (congrArg QuadRoot.Key.profile (QuadRoot.key_unique read run.source.key))
  have opened := commit_iff.mpr ⟨h.setup.size.trans (congrArg Profile.capacity same.symm),
    validRow,ev.payload⟩
  have ok : valid k.profile (vector g.ledger H r) = true := same ▸ validRow
  obtain ⟨x,live⟩ := read_compact ok
  obtain ⟨eq,range⟩ := (read_iff ..).mp live
  have has : Ranged (recovered g.ledger H r k) := by
    rw [recovered,eq,unpack_pack];exact range
  rcases alternatives h.table h.range h.opening has ev.equations with hit|⟨fold,direct⟩
  · exact .inl (.inr ⟨r,k,s,seen,h,ev,opened,hit⟩)
  right
  left
  by_cases correct : decodeE k.profile (g.refs.path H r.issue k) =
      QuadPartial.e k.profile (g.refs.table H r.issue).cells (QuadFold.point r.issue)
  · exact .inl (QuadFold.link_fault issued wrong (h.matching run correct direct))
  · right
    rw [selected,issued,Option.map_some,Option.getD_some]
    exact QuadFold.predicted _ h.fixed correct fold

end Experiment
end Cryptix.CertiAkita.QuadSuccessor.Radix16
