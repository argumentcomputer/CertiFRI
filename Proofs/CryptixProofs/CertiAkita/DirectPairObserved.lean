import CryptixProofs.CertiAkita.DirectPairCandidate

/-!
# Reading the actual pair witnesses

The witness contains the exact headers reconstructed from the two
packets and the arrays decoded from their measured work words. No
inverse lookup by partial-evaluation label is performed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

def observed (ω : World W) : Observation :=
  ⟨T.input ω.2.2.2,cells ω.2.2.2,T.read .first ω,T.read .second ω⟩

def aligned := T.wide = (shape .first x.profile).wide

theorem setup_width (a : Profile) :
    (if (shape .first a).wide then 8388608 else 4194304) = a.capacity := by
  cases a <;> decide +kernel

theorem setup_ok (fit : aligned T x) :
    QuadSetup.derive? x.profile.capacity = some T.setup := by
  have ready := (QuadSetup.receipt_iff ..).mpr T.pinned
  rw [fit,setup_width] at ready
  exact ready

theorem digit_hit (fit : aligned T x) (radius : T.radius ≤ 8)
    (e : Edge) (a b : World W) (H : Hash) (hit : Readout.disputed T e a b) :
    accepts x T.setup ((compare front (observed T cells b) (observed T cells a) (.digit e)).run H) := by
  have eq (y : World W) : (observed T cells y).digits e = T.read e y := by cases e <;> rfl
  have ok := hit.2.2
  have sz : (⟨e,T.wide⟩ : Shape) = shape e x.profile := by rw [fit];rfl
  rw [sz] at ok
  rw [compare,OracleComp.run_pure,accepts,eq,eq]
  rcases ok with ⟨i,different,same,short⟩|binary
  · exact .inl ⟨i,different,same,fun j k => (short j k).trans (Nat.mul_le_mul_left _ radius)⟩
  · exact .inr binary

theorem initial_hit (fit : aligned T x) (a b : World W) (H : Hash)
    (same : Selection.key T front .first b = Selection.key T front .first a)
    (hit : Selection.dispute T x front cells .first a b) :
    accepts x T.setup ((compare front (observed T cells b) (observed T cells a) (.signed .first)).run H) := by
  obtain ⟨left,right,ne,_⟩ := hit
  obtain ⟨p,pd,pr,ph,pc,pu⟩ := Selection.attested T x front cells .first right
  obtain ⟨q,qd,qr,qh,qc,qu⟩ := Selection.attested T x front cells .first left
  have keys := pd.trans ((congrArg Prod.snd same).trans qd.symm)
  have bad := initial_bad p q (source_pair p q keys (by rw [pr,qr];exact ne))
  have setup := Option.some.inj (p.setup.symm.trans (setup_ok T x fit))
  rw [setup,pc,pu,qc,qu] at bad
  rw [compare,OracleComp.run_pure,source?,observed,observed,
    read_head _ _ b.1,read_head _ _ a.1,ph,qh]
  exact ⟨keys,bad⟩

theorem carried_hit (fit : aligned T x) (a b : World W) (J : Hash)
    (oracle : b.1 = join (SignedMask.lanes .second) J a.1)
    (same : Selection.key T front .second b = Selection.key T front .second a)
    (hit : Selection.dispute T x front cells .second a b) :
    accepts x T.setup ((compare front (observed T cells b) (observed T cells a) (.signed .second)).run a.1) := by
  obtain ⟨left,right,ne,_⟩ := hit
  obtain ⟨p,pd,pr,ph,pu,pv⟩ := Selection.attested T x front cells .second right
  obtain ⟨q,qd,qr,qh,qu,qv⟩ := Selection.attested T x front cells .second left
  have keys := pd.trans ((congrArg Prod.snd same).trans qd.symm)
  have bad := child_bad p q (child_pair p q keys (by rw [pr,qr];exact ne))
  have setup := Option.some.inj (p.setup.symm.trans (setup_ok T x fit))
  rw [setup,pu,pv,qu,qv] at bad
  rw [oracle,shared_prior] at ph
  rw [compare,child_run,observed,observed,ph,qh]
  exact ⟨keys,bad⟩

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
