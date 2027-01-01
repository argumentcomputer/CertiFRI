import CryptixProofs.CertiAkita.QuadFoldPrice
import CryptixProofs.CertiAkita.QuadPartialBoundDigits
import CryptixProofs.CertiAkita.QuadRootSplit
import CryptixProofs.CertiAkita.QuadSetup

/-!
# First-fold authentication obligations

The root interpretation observes only root-class queries. A second
source and a proposed partial array must be chosen per seed before
seeing the lane answers. The response may use the entire oracle and
the measured output. These are explicit policy arguments. This file
does not extract them from a hidden recursive witness.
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

structure Table where
  profile : Profile
  cells : Array F

def extent (a : Profile) := a.width * a.width * 1024

def Table.atCell (t : Table) (i j : ℕ) : K :=
  QuadField.scalar (t.cells.getD (i+2^(t.profile.nv/2)*j) 0)

structure Policy where
  tables : Hash → Digest64 → Table
  book : Book

/-- The response is allowed to depend on all measured data, including
additional sections used by a later verifier. -/
abbrev Reader (W : Type) := W → Hash → (p : Problem) → Response p.profile

def Policy.source (P : Policy) (G : Hash) : QuadColumn.Source :=
  fun d => (P.tables G d).atCell

def Policy.table (P : Policy) (H : Hash) (out : Issue) :=
  P.tables (roots H) out.air.root0

def Policy.trial (P : Policy) (H : Hash) (out : Issue) :=
  P.book (rest H) out.challenge

def Small (p : Problem) (z : Response p.profile) : Prop :=
  ∀ j k, (z j k).valMinAbs.natAbs ≤ 2^32

def Problem.response (p : Problem) (H : Hash) (d : Digest64) :=
  Z p.profile p.cells (p.challenges H d)

theorem Problem.small (p : Problem) (H : Hash) (d : Digest64) :
    Small p (p.response H d) :=
  QuadPartial.Z_small _ _ _
    (QuadPartial.draws_valid p.profile (fun i => H (QuadLane.addr d (index p.profile i))))

structure TableOpens (s : Array F) (k : Key) (t : Table) : Prop where
  profile : t.profile = k.profile
  fits : t.cells.size ≤ extent k.profile
  source : commitment s t.cells k.profile = k.row

structure Checks (s : Array F) (k : Key) (out : Issue) (H : Hash)
    (p : Problem) (z : Response p.profile) : Prop where
  profile : p.profile = k.profile
  fits : p.cells.size ≤ extent k.profile
  point : p.point = out.checked.request.point.toList.map model
  source : commitment s p.cells k.profile = k.row
  opening : QuadPartial.opening s p.profile p.reported = out.opening
  direct : QuadPartial.dEval p.profile p.point p.reported = model out.checked.request.value
  height : Small p z
  image : A s p.profile z =
    fun j => ∑ i, convolution (QuadPartial.iota (p.challenges H out.challenge i))
      (T s p.cells p.profile i) j
  folded : contract p.profile p.point (G p.profile z) =
    fun j => ∑ i, convolution (liftCarrier (p.challenges H out.challenge i)) (p.reported i) j

def SourceConflict (s : Array F) (a : Profile) (cells other : Array F) :=
  QuadMatrixCommit.Collision s cells other a.width a.width ∨
  QuadCompress.Collision s (sourceRow s cells a) (sourceRow s other a)

def ResponseConflict (s : Array F) (p : Problem) (H : Hash) (d : Digest64)
    (z : Response p.profile) :=
  let y := p.response H d
  z ≠ y ∧ Small p z ∧ Small p y ∧ A s p.profile z = A s p.profile y

variable {s : Array F} {k : Key} {p : Problem} {t : Table} {out : Issue} {H : Hash}
    {z : Response p.profile}

theorem Checks.source_cases (ref : TableOpens s k t) (h : Checks s k out H p z) :
    (∀ i, t.cells.getD i 0 = p.cells.getD i 0) ∨
      SourceConflict s k.profile t.cells p.cells := by
  by_cases same : padded t.cells (extent k.profile) = padded p.cells (extent k.profile)
  · left
    intro i
    rw [← padded_at ref.fits i,← padded_at h.fits i,same]
  · right
    apply QuadCompress.commitment_binding_bytes same
    exact congrArg encodeRow (ref.source.trans h.source.symm)

theorem Checks.response_cases (h : Checks s k out H p z) :
    p.Folded H out.challenge ∨ ResponseConflict s p H out.challenge z := by
  by_cases same : z = p.response H out.challenge
  · left
    have eq := h.folded
    rw [same] at eq
    exact eq
  · right
    exact ⟨same,h.height,p.small _ _,h.image.trans
      (QuadPartial.A_Z s p.cells p.profile (p.challenges H out.challenge)).symm⟩

end Cryptix.CertiAkita.QuadFold
