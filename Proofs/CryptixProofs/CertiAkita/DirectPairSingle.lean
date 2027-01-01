import CryptixProofs.CertiAkita.DirectPairCached
import CryptixProofs.CertiAkita.DirectPairSingleRowsWire
import CryptixProofs.CertiAkita.DirectPairChoose

/-!
# The single-outcome witness program

A single bank feeds both the replay of the first product and
the parent response. With the resulting child header, its bank
can also be read exactly once. The computation examines at most
fourteen concrete rows from the measured outcome and uses the
same score and wire format as the four fresh comparisons.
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

def auditRows (front : Front) (s : Array F) (a : Observation) : Calls (List Output) :=
  match head? front a.packet with
  | none => .pure []
  | some h =>
    (bankReads (parentSeed h) h.x.profile.width).bind fun tab =>
      (cachedCarry a.packet h tab).bind fun result =>
        match result with
        | none => .pure []
        | some k =>
          (childReads k).bind fun next =>
            .pure (@sourceOutputs _ (ShellTape.ofHash tab) h s a.cells a.u ++
              @carriedOutputs _ (ShellTape.ofHash next) k s a.u a.v)

def auditOne (front : Front) (s : Array F) (a : Observation) : Program Output :=
  (auditRows front s a).bind fun rows => .pure (pickPinned s rows)

theorem auditRows_bound (front : Front) (s : Array F) (a : Observation) :
    (auditRows front s a).QueryBound 1389 := by
  unfold auditRows
  split
  · trivial
  · next h _ =>
    have bound := (bank_bound (parentSeed h) h.x.profile.width).mono (first_room _)
    rw [show 1389 = 1024+(109+256) from rfl]
    apply OracleComp.QueryBound.bind bound
    intro tab
    apply OracleComp.QueryBound.bind (cached_bound a.packet h tab)
    intro result
    cases result
    · trivial
    · next k => exact (child_bound k).bind (m:=0) fun _ => by trivial

theorem auditOne_bound (front : Front) (s : Array F) (a : Observation) :
    (auditOne front s a).QueryBound 1389 :=
  (auditRows_bound front s a).bind (m:=0) (fun _ => by trivial)

theorem bank_rows (h : Header) (s cells u : Array F) (H : Hash) :
    @sourceOutputs _ (ShellTape.ofHash (sourceTape h H)) h s cells u =
      @sourceOutputs _ (tape H) h s cells u := by
  unfold sourceOutputs
  rw [honest_cache₁]

theorem bank_child (k : Second.Header) (s u v : Array F) (H : Hash) :
    @carriedOutputs _ (ShellTape.ofHash ((childReads k).run H)) k s u v =
      @carriedOutputs _ (tape H) k s u v := by
  unfold carriedOutputs
  rw [honest_cache₂]

theorem scan (front : Front) (s : Array F) (a : Observation) (H : Hash) :
    (auditRows front s a).run H =
      match head? front a.packet, Sequential.middle (frozen front H) a.packet H with
      | some h, some k =>
        @sourceOutputs _ (tape H) h s a.cells a.u ++ @carriedOutputs _ (tape H) k s a.u a.v
      | _, _ => [] := by
  unfold auditRows
  cases head : head? front a.packet with
  | none => rfl
  | some h =>
    have replayed := cached_exact front a.packet h H
    rw [carry_exact] at replayed
    have hit := head
    rw [read_head front _ H] at hit
    rw [Sequential.middle,Sequential.first,hit,Option.bind_some]
    rw [OracleComp.run_bind,OracleComp.run_bind]
    unfold sourceTape at replayed
    rw [replayed]
    cases (Sequential.afterFirst (frozen front H) a.packet H h).bind
      (Sequential.nextHeader a.packet) with
    | none => rfl
    | some k =>
      rw [OracleComp.run_bind,OracleComp.run_pure,bank_child]
      exact congrArg (· ++ _) (bank_rows h s a.cells a.u H)

theorem scan_cap (front : Front) (s : Array F) (a : Observation) (H : Hash) :
    ((auditRows front s a).run H).length ≤ 14 ∧ Wire.Covered ((auditRows front s a).run H) := by
  let inst : ShellTape Space := tape H
  rw [scan]
  split
  · next h k _ _ =>
    rw [List.length_append,sourceOutputs_length,carriedOutputs_length]
    exact ⟨le_rfl,(Wire.sourceOutputs_covered h s _ _).append (Wire.carriedOutputs_covered k s _ _)⟩
  · exact ⟨Nat.zero_le _,Wire.empty⟩

theorem auditOne_code {n : ℕ} (front : Front) (s : Array F) (a : Observation) (H : Hash)
    (pin : QuadSetup.Receipt n s) :
    ∃ w, witnessFormat.code ((auditOne front s a).run H) = some w := by
  rw [auditOne,OracleComp.run_bind,OracleComp.run_pure]
  exact chosen_code pin (scan_cap front s a H).2

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
