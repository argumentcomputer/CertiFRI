import CryptixProofs.CertiAkita.QuadSuccessorAnchor
import CryptixProofs.CertiAkita.QuadSuccessorCommitment

/-!
# Events for an adaptive hidden successor

The continuation can further restrict acceptance. Neither the read
nor the continuation has to be independent of the oracle. Failure to
supply pre-lane references, failure to recover an accepted vector and
bounded row disagreements are three distinct obligations.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)
open LinkPath (Hash)
open QuadFold (Issue Run point lanes)
open QuadPartial (e T recover liftCarrier contract G)
open QuadTrace (convolution)
open Cryptix.CertiWHIR (WhirHashOracle)
open WideAir (Public)
open Cryptix.CertiFRI.P3 (Digest64)
open QuadRootSplit (roots)
open QuadLane (rest)
open QuadFold (Table TableOpens Problem Book Policy issue base Failure LinkFault Predicted selected)

open scoped Classical

structure Game (W : Type) where
  refs : References
  air : WhirHashOracle
  statement : Public
  bytes : W → Packet
  later : W → Hash → Prop
  payload : W → Hash → ByteArray
  read : W → Hash → Option (Array F)

namespace Game

variable {W : Type} (g : Game W)

def Wrong (w : W) (H : Hash) : Prop :=
  g.later w H ∧ Failure g.refs.policy g.air g.statement (g.bytes w) H

def Issued (w : W) (H : Hash) (out : Issue) (k : Key) : Prop :=
  g.later w H ∧ issue g.air H g.statement (g.bytes w) = some out ∧
    (base (g.bytes w)).key? = some k

def Unanchored (w : W) (H : Hash) : Prop :=
  ∃ out k, g.Issued w H out k ∧ ¬ ∃ s, Anchored g.refs s k out H

def Missing (w : W) (H : Hash) : Prop :=
  ∃ out k s, g.Issued w H out k ∧ Anchored g.refs s k out H ∧
    ¬ ∃ v, g.read w H = some v ∧ Next.Opens s k.profile v (g.payload w H) ∧
      Accepts s k out H v

def Disagreement (w : W) (H : Hash) : Prop :=
  ∃ out k s v x, g.Issued w H out k ∧ Anchored g.refs s k out H ∧
    g.read w H = some v ∧ Next.Opens s k.profile v (g.payload w H) ∧
    read? k.profile v = some x ∧ Equations s k out H x ∧
    Conflict s (g.refs.table H out).cells out H (g.refs.path H out k) x

def Residual (w : W) (H : Hash) : Prop :=
  LinkFault g.refs.policy g.air g.statement (g.bytes w) H ∨
    Predicted g.refs.book (selected g.air g.statement (g.bytes w) H) H

theorem split (w : W) (H : Hash) (bad : g.Wrong w H) :
    ((g.Unanchored w H ∨ g.Missing w H) ∨ g.Disagreement w H) ∨ g.Residual w H := by
  obtain ⟨later,out,yes,wrong⟩ := bad
  obtain ⟨k,ax,r⟩ := QuadFold.run yes
  have issued : g.Issued w H out k := ⟨later,yes,r.source.key⟩
  by_cases available : ∃ s, Anchored g.refs s k out H
  case neg => exact .inl (.inl (.inl ⟨out,k,issued,available⟩))
  obtain ⟨s,h⟩ := available
  by_cases found : ∃ v, g.read w H = some v ∧ Next.Opens s k.profile v (g.payload w H) ∧
      Accepts s k out H v
  case neg => exact .inl (.inl (.inr ⟨out,k,s,issued,h,found⟩))
  obtain ⟨v,read,opened,x,parsed,ok⟩ := found
  have rx := ((read_iff ..).mp parsed).2
  rcases alternatives h.table h.range h.opening rx ok with hit|⟨fold,direct⟩
  · exact .inl (.inr ⟨out,k,s,v,x,issued,h,read,opened,parsed,ok,hit⟩)
  right
  by_cases correct : decodeE k.profile (g.refs.path H out k) =
      e k.profile (g.refs.table H out).cells (point out)
  · exact .inl (QuadFold.link_fault yes wrong (h.matching r correct direct))
  · right
    rw [selected,yes,Option.map_some,Option.getD_some]
    exact QuadFold.predicted _ h.fixed correct fold

end Game
end Cryptix.CertiAkita.QuadSuccessor
