import Cryptix.CertiAkita.TerminalVerifier
import CryptixProofs.CertiAkita.TerminalInverse
import CryptixProofs.CertiAkita.TerminalRepetition

/-!
# Adaptive terminal bounds on the exact additional bytes

Fix the original oracle, permitting an arbitrary quantum prover to
depend on that entire function. Only the additional oracle is sampled
here. The joint experiment removes the conditioning separately.
-/

noncomputable section

namespace Cryptix.CertiAkita.TerminalBatch

open scoped Classical
open TerminalExtract (WeakOpening determinant)
open Cryptix.CertiFRI.Qrom (measProb measProb_mono)

variable {q : ℕ} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ)
  (k : ℕ) (f : Qrom.Frame q)

def atOpening (a : Opening q) :=
  terminal p a (Params.replay o f.commitment f.point f.value a.proof).1.finalPoint

def original : Qrom.Frame q :=
  {f with bytes := TerminalPacket.prefix p o.tries f.bytes}

def passes (G : Key p o.tries × Fin k → Word) :=
  verifyPacket p o f.commitment f.point f.value k G f.bytes = true

/-- The witness must open the statement from this packet, with the
original claimed value, public images and partials. -/
def hasWitness : Prop :=
  ∃ a, Wire.decodeOpening p o (original p o f).bytes = some a ∧
    ∃ z, WeakOpening (atOpening p o f a) z

def selected : Key p o.tries :=
  match TerminalPacket.decode? p o.tries k f.bytes with
  | none => defaultKey p o.tries
  | some z => key p o.tries f.commitment f.point f.value z.1
      (Params.replay o f.commitment f.point f.value z.1.proof).1.finalPoint

theorem passed_data (G : Key p o.tries × Fin k → Word) (h : passes p o k f G) :
    ∃ a, Wire.decodeOpening p o (original p o f).bytes = some a ∧
      p.verifyOpening o f.commitment f.point f.value a = true ∧
      statement p o.tries (selected p o k f) = atOpening p o f a ∧
      ∀ i, TerminalExtract.possible (atOpening p o f a)
        (OracleReplay.Tagged.finalChallenge (atOpening p o f a) (G (selected p o k f,i))) := by
  obtain ⟨_,z,hz,hv,checks⟩ := (verifyPacket_iff ..).mp h
  have shape : z.1.proof.images.length = 2^p.tail ∧
      z.1.proof.terminal.partials.length = 2^p.tail ∧
      (Params.replay o f.commitment f.point f.value z.1.proof).1.finalPoint.blocks.length =
        p.tail := by
    unfold Params.verifyOpening at hv
    dsimp only at hv
    split at hv
    · have a := p.accepted_shape _ _ _ _ _ (Bool.and_eq_true_iff.mp hv).2
      exact ⟨a.2.2.2.1,a.2.2.2.2,a.1.2.2.2.2.2⟩
    · contradiction
  have eq : statement p o.tries (selected p o k f) = atOpening p o f z.1 := by
    rw [selected,hz]
    exact key_statement p o.tries _ _ _ _ _ shape.1 shape.2.1 shape.2.2
  refine ⟨z.1,TerminalPacket.decode_prefix p o k f.bytes z hz,hv,eq,fun i => ⟨z.2 i,?_⟩⟩
  have one : check (statement p o.tries (selected p o k f)) (G (selected p o k f,i))
      (z.2 i) = true := by
    rw [selected,hz]
    exact (checkAll_iff ..).mp checks i
  rwa [eq,check_eq] at one

/-- The submitted prefix and nonce can depend on all the adversary
queries. No choice of slot order or subset is supplied by the packet. -/
theorem rare_of_pass (G : Key p o.tries × Fin k → Word) (h : passes p o k f G)
    (missing : ¬hasWitness p o f) :
    rare (statement p o.tries (selected p o k f)) (fun i => G (selected p o k f,i)) := by
  obtain ⟨a,hd,_,eq,each⟩ := passed_data p o k f G h
  rw [eq]
  exact ⟨fun z => missing ⟨a,hd,z⟩,each⟩

/-- The failure event for the executable solver on the unit branch. -/
def failedUnit : Prop :=
  (∃ a, Wire.decodeOpening p o (original p o f).bytes = some a ∧
    ∃ u : R q, u * determinant (atOpening p o f a) = ⟨1,0⟩) ∧
      extractBytes? p o f.commitment f.point f.value (original p o f).bytes = none

theorem no_witness_of_failed (hq : Nat.Prime q) (odd : 2 < q)
    (G : Key p o.tries × Fin k → Word) (h : passes p o k f G)
    (bad : failedUnit p o f) : ¬hasWitness p o f := by
  obtain ⟨a,ha,ok,_⟩ := passed_data p o k f G h
  obtain ⟨⟨b,hb,unit⟩,none⟩ := bad
  intro hw
  obtain ⟨c,hc,w⟩ := hw
  obtain rfl := Option.some.inj (ha.symm.trans hb)
  obtain rfl := Option.some.inj (ha.symm.trans hc)
  have done := (solved_iff p o f.commitment f.point f.value (original p o f).bytes).mpr
    ⟨_,Wire.encode_decode_opening _ _ _ _ ha,ok,
      TerminalExtract.autoSolve_complete _ hq odd unit w⟩
  simp only [verifySolved,none,Option.isSome_none,Bool.false_eq_true] at done

variable {W : Type} [Fintype W] (frame : W → Qrom.Frame q)
  (A : Qrom.Prover (Key p o.tries × Fin k) Word W)
  (op : Word → Equiv.Perm Word) (hop : ∀ u, op u (0,0) = u)
  (inv : ∀ u, Function.Involutive (op u)) (Q : ℕ)

omit [NeZero q] in
private theorem monotone (P R : W → (Key p o.tries × Fin k → Word) → Prop)
    (step : ∀ w G, P w G → R w G) :
    Qrom.probability A op Q P ≤ Qrom.probability A op Q R := by
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G _ => ?_) (by positivity)
  apply measProb_mono
  exact fun a => step a.2.2 G

include hop inv

theorem byte_bound (half : Fin q) (hh : half+half = 1) (width : 2^p.tail ≤ 256) :
    Qrom.probability A op Q (fun w G => passes p o k (frame w) G ∧
      ¬hasWitness p o (frame w)) ≤ error k Q := by
  refine le_trans ?_ (adaptive_bound p o.tries k (fun w => selected p o k (frame w))
    half hh width A op hop inv Q)
  exact monotone p o k A op Q _ _ fun _ _ h => rare_of_pass p o k _ _ h.1 h.2

theorem byte_bound_128 (half : Fin q) (hh : half+half = 1) (width : 2^p.tail ≤ 256)
    (hk : 264 ≤ k) :
    Qrom.probability A op Q (fun w G => passes p o k (frame w) G ∧
      ¬hasWitness p o (frame w)) ≤ (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 :=
  (byte_bound p o k frame A op hop inv Q half hh width).trans (error_128 Q hk)

/-- A concrete straight-line extractor replaces the existence statement
whenever the public determinant is a unit. -/
theorem extraction_bound_128 (hq : Nat.Prime q) (odd : 2 < q)
    (width : 2^p.tail ≤ 256) (hk : 264 ≤ k) :
    Qrom.probability A op Q (fun w G => passes p o k (frame w) G ∧
      failedUnit p o (frame w)) ≤ (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 := by
  refine le_trans ?_ (byte_bound_128 p o k frame A op hop inv Q _
    (TerminalExtract.half_add hq odd) width hk)
  exact monotone p o k A op Q _ _ fun _ G h =>
    ⟨h.1,no_witness_of_failed p o k _ hq odd G h.1 h.2⟩

end Cryptix.CertiAkita.TerminalBatch
