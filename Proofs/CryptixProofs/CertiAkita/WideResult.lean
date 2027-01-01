import CryptixProofs.CertiAkita.WideGame
import CryptixProofs.CertiAkita.WideAirPrefixPublic
import CryptixProofs.CertiAkita.WideSlotsMleArray

/-!
# Wide opening receipt and conditional RAM guarantee

The executable reads the GKR and both sum-check transcripts and
returns an opening request. This theorem bounds the event of false
memory semantics when the committed interpretation supplies the raw
interactions in that transcript and their rational evaluation agrees
with the verifier. Proving those facts from the openings is separate.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideBalance

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop3Air
open BlindedHop.Weighted
open WideAir (Public Obligations)
open WideAirPrefix (Receipt Trace Linked)
open WideSlotsMle (point model asPoint num den represents)
open Cryptix.CertiWHIR.Exec.Refines (arrayTableExt5)
open scoped Classical

def LeafValues (t : Trace) : Prop :=
  let r := t.gkr.2.2.1.extract 0 4
  let a := t.eval
  ∃ (size : r.size = 4) (n d : Array GoldilocksExt5) (hn : n.size = 2^4) (hd : d.size = 2^4),
    represents t.alpha t.beta a.zHi a.row a.shift n d ∧
    let z := point (asPoint r size)
    model (a.luNum,a.luDen) =
      (Multilinear.mleEval (fun i => arrayTableExt5 n hn i + num t.alpha t.beta a.row i) z,
       Multilinear.mleEval (fun i => arrayTableExt5 d hd i + den t.alpha t.beta a.row i) z)

structure Decoded (H : WhirHashOracle) (x : Public) (b : Packet) (o : Obligations)
    (t : Trace) : Prop where
  linked : Linked H x b.ctx b.air o.shape o.air t
  receipt : Receipt H x b.ctx b.air o.shape o.pcs.root t.alpha t.beta
  leaves : LeafValues t
  publicSum : t.rat.toModel = rational (WideAirPrefix.positive (WideAir.entries x))
    t.alpha.toModel t.beta.toModel

theorem decode {H : WhirHashOracle} {x : Public} {b : Packet} {o : Obligations}
    (ok : WideAir.prepareWith H x b.ctx b.pcs b.air = some o) : ∃ t, Decoded H x b o t := by
  obtain ⟨t,h,r⟩ := WideAirPrefix.prepared_complete ok
  exact ⟨t,h,r,WideSlotsMle.arrays h.airChecks.leaves,h.public_rat⟩

/-- The algebraic assumptions identify the exact raw messages, with
the public boundary on the opposite side of the equality. -/
def Memory (p : Policy) (x : Public) (o : Obligations) (t : Trace) :=
  ∀ (xs : Bus Fp5Model) (trace : List WideMemory.Row)
    (other : List WideSupply.Triple) (rest : List WideMemory.Item),
    (p.items o.pcs.root).Perm (xs ++ WideAirPrefix.negative (WideAir.entries x)) →
    WideMemory.Layout trace hop3Cdhz25ProdConfig.memSize other rest (p.items o.pcs.root) →
    trace.length = 2^(o.shape.logN-2) → other.length ≤ 32 * trace.length →
    rational xs t.alpha.toModel t.beta.toModel = t.rat.toModel →
    WideMemory.Sound trace hop3Cdhz25ProdConfig.memSize

theorem height (s : WideAir.Shape) : 2^(s.logN-2) ≤ (2:ℕ)^32 := by
  rcases s with ⟨tier,_,_,_,_⟩
  change 2^((Hop4Air.hop3TierParams tier).logNumRows - 2) ≤ (2:ℕ)^32
  cases tier <;> decide +kernel

theorem consequence {D : Table} {p : Policy} {x : Public} {b : Packet} {o : Obligations}
    {t : Trace} (ok : Accurate p D x b o) (h : Decoded (db D) x b o t) :
    Memory p x o t := by
  obtain ⟨α,β,read,g₁,g₂⟩ := ok
  obtain ⟨rfl,rfl⟩ := read.unique h.receipt
  intro xs trace other rest order plan rows extra check
  exact sound plan (rows.le.trans (height o.shape)) extra (by decide) g₁ g₂
    (fun _ => (h.linked.perm_zero_iff order).mpr check)

variable {W : Type*} (p : Policy) (x : Public) (input : Adv W → Packet)

def Failure (st : Outcome W 3) :=
  let b := input (verSavedAdv st.1)
  ∃ o, b.run x st.2 = some o ∧
    ¬ ∃ t, Decoded (db st.2) x b o t ∧ Memory p x o t

theorem failure_cases (st : Outcome W 3) (h : Failure p x input st) : Error p x input 3 st := by
  obtain ⟨o,run,none⟩ := h
  obtain ⟨t,read⟩ := decode (b := input (verSavedAdv st.1)) run
  exact ⟨o,run,fun ok => none ⟨t,read,consequence ok read⟩⟩

theorem memory_bound [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
    (unitary : ∀ k, IsUnitary (advU k)) {ψ : QState (Adv W)}
    (init : IsUnitState ψ) (q : ℕ) (small : q+3 ≤ 2^64) :
    measProb (Failure p x input) (experiment (comp x input) unitary init q 3) ≤ budget (q+3) := by
  have bound := outcome_le p (comp x input) unitary init q 3 (Failure p x input)
    (fun a => (input a).bound x) (fun st h =>
      split_error p x input 3 st (failure_cases p x input st h))
  exact bound.trans (by simpa only [Nat.cast_ofNat] using fits q small)

end Cryptix.CertiAkita.WideBalance
