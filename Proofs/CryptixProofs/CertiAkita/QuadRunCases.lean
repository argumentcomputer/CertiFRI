import CryptixProofs.CertiAkita.QuadRunPath
import CryptixProofs.CertiAkita.QuadColumn
import CryptixProofs.CertiAkita.QuadSignReceipt
import CryptixProofs.CertiAkita.QuadPostFault

/-!
# From the opening equation to all twenty AIR columns

An incorrect signed report is priced even when the actual diagonal
sums are large. Once the reports agree, a large cell implies the
signed-probe event. Only then do we use the integer bound on the
actual moments. The final mixed equality concerns the original
twenty Goldilocks extension targets.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open QuadCheck (Packet reduceWith)
open QuadKernel (Checked)
open QuadPath (channel d0 d1 boundKey postView postPrior)
open QuadColumn (Source matrix)
open QuadField (K)
open LinkDigest (Space toDigest)
open LinkPath (Hash)
open LinkCoin (goldStream signStream gold golds golds_eq_map fields)
open WideAir (Public)
open Qrom (Prover probability xor)
open scoped Classical

variable {X : Source} {A : WhirHashOracle} {x : Public} {b : Packet} {H : Hash}
    {o : OuterAirTransparentResult} {c : Checked} {a : LinkAxis.Axes}

def Correct (X : Source) (o : OuterAirTransparentResult) (c : Checked) : Prop :=
  ¬QuadSign.Bad (matrix X o.root0 c.header.nv) ∧
    ∀ i, LinkAxis.targets o i = QuadColumn.values X o.root0 c.header.nv o i

def ReportError (X : Source) (A : WhirHashOracle) (x : Public) (p : QuadPath.Input)
    (H : Hash) : Prop :=
  QuadFault.PostBad X A x (postPrior H) p.seed (boundKey H p) (postView H (d1 H p))

def GoldError (X : Source) (A : WhirHashOracle) (x : Public) (p : QuadPath.Input)
    (H : Hash) : Prop :=
  QuadColumn.MixerBad X A x p.seed (goldStream.view H (d0 H p))

def SignError (X : Source) (A : WhirHashOracle) (x : Public) (p : QuadPath.Input)
    (H : Hash) : Prop :=
  QuadSign.SignBad X A x p.seed (signStream.view H (d0 H p))

attribute [local irreducible] LinkWire.gold? gold golds LinkDigest.blake QuadPath.channel

theorem field_gold {t : QuadWire.Header} {nv : ℕ} {ctx air wire : ByteArray}
    {root : Cryptix.CertiFRI.P3.Digest64} (h : QuadHeader.Receipt H nv ctx root air wire t) :
    golds (goldStream.view H (toDigest t.seed)) = some t.gold := by
  have same (ns : List ℕ) (ok : ∀ i ∈ ns, i < 5) :
      ns.mapM (fun i => if hi : i < 5 then
        gold (goldStream.view H (toDigest t.seed)) ⟨i,hi⟩ else none) =
      ns.mapM ((fields H).gold t.seed) := by
    induction ns with
    | nil => rfl
    | cons i ns ih =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
      rw [List.mapM_cons,List.mapM_cons,ih rest,dite_eq_left first]
      have hit := show (fields H).gold t.seed i =
          gold (goldStream.view H (toDigest t.seed)) ⟨i,first⟩ from
        dite_eq_left first
      rw [hit]
  have matched := h.gold
  rw [QuadPath.channel_gold] at matched
  unfold LinkWire.componentCount at matched
  rw [golds_eq_map,same _ (fun _ hi => List.mem_range.mp hi),matched]
  exact congrArg some Array.toArray_toList

theorem Run.cases (r : Run A x b H o c a) (initial : Initial X H o c a)
    (bad : ¬Correct X o c) :
    ReportError X A x (pick A x b) H ∨ GoldError X A x (pick A x b) H ∨
      SignError X A x (pick A x b) H := by
  rw [r.chosen,ReportError,GoldError,SignError,QuadPath.chosen_key,
    QuadPath.chosen_state,QuadPath.chosen_seed]
  let M := matrix X o.root0 c.header.nv
  have post := QuadFault.post_bad X r.header r.air r.dim r.axes initial
  by_cases reports : ∀ i, (QuadHeader.reports c.header i : K) =
      QuadDot.reports (channel H) c.header M i
  · by_cases big : QuadSign.Bad M
    · right; right
      exact QuadSign.sign_receipt (X := X) r.header r.air r.dim
        (QuadSign.miss_of_reports big r.header.checked.reportBound reports)
    · by_cases moments : LinkLift.unflatten c.header.moments = QuadDot.moments M a
      · right; left
        refine QuadColumn.mixer_bad (s := r.header.startKey) r.dim r.axes ?_ r.air (field_gold r.header) ?_
        · rw [QuadPath.root_eq r.header]
          exact moments
        · rw [QuadPath.root_eq r.header]
          exact not_forall.mp (fun eq => bad ⟨big,eq⟩)
      · exact .inl (post (.inl ⟨QuadSign.moments_bound r.header.selected M a big,moments⟩))
  · exact .inl (post (.inr (not_forall.mp reports)))

end Cryptix.CertiAkita.QuadGame
