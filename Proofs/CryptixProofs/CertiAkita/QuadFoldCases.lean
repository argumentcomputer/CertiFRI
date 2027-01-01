import CryptixProofs.CertiAkita.QuadFoldEvidence

/-!
# The opening event at the actual p275 request

These events use two oracle views. The reference table sees the
root domain. A first-fold interpretation sees everything except
the lane answers. Even if a response is chosen from the entire
oracle, a different bounded response with the same A image is
charged explicitly.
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
open QuadShell (Challenge Valid)
open QuadLane (Pick Target rest mask draw index)
open QuadTrace (convolution)
open QuadPartial (Partial liftCarrier)
open Qrom (Prover probability xor)
open scoped Classical
open QuadMatrixCommit (padded padded_at)
open QuadPartial (Response Challenges Z A G contract T e)
open QuadRootSplit (roots)

variable {s : Array F} {k : Key} {p : Problem} {t : Table} {out : Issue} {H : Hash}
    {z : Response p.profile} {A : WhirHashOracle} {x : Public} {b : Packet} {a : LinkAxis.Axes}

attribute [local irreducible] QuadCube.evaluate QuadPartial.grid QuadColumn.matrix

theorem Checks.matches (h : Checks s k out H p z)
    (ref : TableOpens s k t) (r : Run A x b H out k a)
    (X : QuadColumn.Source) (table : X out.air.root0 = t.atCell)
    (same : ∀ i, t.cells.getD i 0 = p.cells.getD i 0)
    (ok : p.reported = p.honest) : QuadGame.Matches X out.air out.checked := by
  have count : p.point.length = p.profile.nv := by
    rw [h.point,List.length_map,Array.length_toList,r.point,h.profile]
  have dim : out.checked.header.nv = p.profile.nv :=
    r.source.dimension.trans (congrArg Profile.nv h.profile.symm)
  have eq : QuadColumn.matrix X out.air.root0 p.profile.nv =
      QuadPartial.grid p.profile p.cells := by
    funext i j
    unfold QuadColumn.matrix QuadPartial.grid
    rw [table,Table.atCell,ref.profile,← h.profile,same]
    rfl
  have value := h.direct.symm
  rw [ok,Problem.honest,QuadPartial.direct _ _ _ count] at value
  rw [QuadGame.Matches,dim,eq,← h.point]
  exact value

variable {W : Type}

def Ready (P : Policy) (read : Reader W) (w : W) (H : Hash)
    (k : Key) (out : Issue) (s : Array F) :=
  let p := P.trial H out
  QuadSetup.Receipt k.profile.capacity s ∧ TableOpens s k (P.table H out) ∧
    Checks s k out H p (read w H p)

def Conflict (P : Policy) (read : Reader W) (w : W) (H : Hash)
    (k : Key) (out : Issue) (s : Array F) :=
  let p := P.trial H out
  SourceConflict s k.profile (P.table H out).cells p.cells ∨
    ResponseConflict s p H out.challenge (read w H p)

def Unresolved (P : Policy) (read : Reader W) (A : WhirHashOracle) (x : Public)
    (w : W) (b : Packet) (H : Hash) : Prop :=
  ∃ out k, issue A H x b = some out ∧ (base b).key? = some k ∧
    ((¬ ∃ s, Ready P read w H k out s) ∨
      ∃ s, Ready P read w H k out s ∧ Conflict P read w H k out s)

def Failure (P : Policy) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash) :=
  ∃ out, issue A H x b = some out ∧
    ¬ QuadGame.Correct (P.source (roots H)) out.air out.checked

def LinkFault (P : Policy) (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash) :=
  let X := P.source (roots H)
  QuadGame.Failure X A x (base b).link H ∧ ¬ QuadGame.OpeningError X A x (base b).link H

theorem link_fault {P : Policy} (yes : issue A H x b = some out)
    (wrong : ¬QuadGame.Correct (P.source (roots H)) out.air out.checked)
    (ok : QuadGame.Matches (P.source (roots H)) out.air out.checked) :
    LinkFault P A x b H := by
  obtain ⟨_,_,replay,_⟩ := (issue_iff ..).mp yes
  have link := ((QuadRoot.reduce_iff ..).mp replay).2
  refine ⟨⟨_,_,link,wrong⟩,?_⟩
  rintro ⟨o,c,other,fail⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (other.symm.trans link))
  exact fail ok

theorem split {P : Policy} (read : Reader W) (w : W)
    (bad : Failure P A x b H) :
    Unresolved P read A x w b H ∨
      LinkFault P A x b H ∨ Predicted P.book (selected A x b H) H := by
  obtain ⟨out,yes,wrong⟩ := bad
  obtain ⟨k,a,r⟩ := run yes
  by_cases haveWitness : ∃ s, Ready P read w H k out s
  · obtain ⟨s,ready⟩ := haveWitness
    by_cases conflict : Conflict P read w H k out s
    · exact .inl ⟨out,k,yes,r.source.key,.inr ⟨s,ready,conflict⟩⟩
    right
    obtain ⟨_,ref,h⟩ := ready
    have same := (h.source_cases ref).resolve_right (fun hit => conflict (.inl hit))
    have fold := h.response_cases.resolve_right (fun hit => conflict (.inr hit))
    by_cases correct : (P.trial H out).reported = (P.trial H out).honest
    · exact .inl (link_fault yes wrong (h.matches ref r _ rfl same correct))
    · right
      rw [selected,yes,Option.map_some,Option.getD_some]
      exact predicted (P.trial H out) rfl correct fold
  · exact .inl ⟨out,k,yes,r.source.key,.inl haveWitness⟩

end Cryptix.CertiAkita.QuadFold
