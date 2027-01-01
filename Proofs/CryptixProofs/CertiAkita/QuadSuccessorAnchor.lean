import CryptixProofs.CertiAkita.QuadSuccessorAlternatives

/-!
# Oracle views for the first private successor

The root table sees only root queries. The reference opening and its
statement are indexed by the seed and see no lanes. Opening a path
for the actual compressed row suffices. It need not be canonical.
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

structure Anchor where
  root : Digest64
  point : List L
  path : (a : Profile) → Path (2*a.width)

structure References where
  tables : Hash → Digest64 → Table
  anchors : Hash → Digest64 → Anchor

namespace References

def book (P : References) : Book := fun G d =>
  let ref := P.anchors G d
  let t := P.tables (roots G) ref.root
  ⟨t.profile,t.cells,ref.point,decodeE t.profile (ref.path t.profile)⟩

def policy (P : References) : Policy := ⟨P.tables,P.book⟩

def table (P : References) (H : Hash) (out : Issue) :=
  P.tables (roots H) out.air.root0

def before (P : References) (H : Hash) (out : Issue) :=
  P.anchors (rest H) out.challenge

def path (P : References) (H : Hash) (out : Issue) (k : Key) :=
  (P.before H out).path k.profile

end References

structure Anchored (P : References) (s : Array F) (k : Key) (out : Issue) (H : Hash) : Prop where
  setup : QuadSetup.Receipt k.profile.capacity s
  table : TableOpens s k (P.table H out)
  root : (P.before H out).root = out.air.root0
  location : (P.before H out).point = point out
  range : (P.path H out k).Ranged
  opening : (P.path H out k).Equations s out.opening

theorem roots_rest (H : Hash) : roots (rest H) = roots H := by
  funext z
  by_cases h : LinkCoin.tagCode z = 275 <;> simp [roots,rest,h]

variable {P : References} {s : Array F} {k : Key} {out : Issue} {H : Hash}
    {A : WhirHashOracle} {pub : Public} {b : Packet} {ax : LinkAxis.Axes}

theorem Anchored.fixed (h : Anchored P s k out H) :
    P.book (rest H) out.challenge =
      comparison k (P.table H out).cells out (P.path H out k) := by
  change (let ref := P.before H out
          let t := P.tables (roots (rest H)) ref.root
          Problem.mk t.profile t.cells ref.point (decodeE t.profile (ref.path t.profile))) = _
  dsimp only
  rw [roots_rest,h.root,h.location]
  have prof : (P.tables (roots H) out.air.root0).profile = k.profile := h.table.profile
  rw [prof]
  rfl

attribute [local irreducible] QuadCube.evaluate QuadPartial.grid QuadColumn.matrix

theorem Anchored.matching (h : Anchored P s k out H) (r : Run A pub b H out k ax)
    (correct : decodeE k.profile (P.path H out k) =
      e k.profile (P.table H out).cells (point out))
    (direct : recover k.profile (point out) (decodeE k.profile (P.path H out k)) =
      model out.checked.request.value) :
    QuadGame.Matches (P.policy.source (roots H)) out.air out.checked := by
  have len : (point out).length = k.profile.nv := by
    rw [point,List.length_map,Array.length_toList,r.point]
  have eq : QuadColumn.matrix (P.policy.source (roots H)) out.air.root0 k.profile.nv =
      QuadPartial.grid k.profile (P.table H out).cells := by
    funext i j
    unfold QuadColumn.matrix QuadPartial.grid
    change (P.table H out).atCell _ _ = _
    rw [Table.atCell,h.table.profile]
    rfl
  rw [correct,QuadPartial.recover_eq _ _ _ len] at direct
  rw [QuadGame.Matches,r.source.dimension,eq]
  exact direct.symm

end Cryptix.CertiAkita.QuadSuccessor
