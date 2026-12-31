import CryptixProofs.CertiAkita.OracleReplayRecorded
import CryptixProofs.CertiAkita.NonVacuity

/-!
# A finite tagged oracle for the one-fold reference model

Fix the setup, field and allowed number of terminal attempts before
choosing an oracle. Each call has a stage-specific message, a position
and the previous chaining value. Its 512-bit answer is split into a
256-bit linking value and a separate 256-bit coin source. The final
reply has no outgoing edge, so a terminal wider than 128 blocks
can use its other half for another 128 sign choices. Field draws
discard the incomplete interval at the top by rejecting the whole frame.
The root and terminal use the reference four signed monomials.

This is an ideal finite experiment. It does not implement the local
SHAKE256 transcript or either upstream transcript.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

abbrev Half := Fin (2^256)
abbrev Word := Half × Half

private theorem pair_card (n : ℕ) : Fintype.card (Fin (2^n) × Fin (2^n)) = 2^(n+n) := by
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_add]

set_option exponentiation.threshold 512 in
theorem word_card : Fintype.card Word = 2^512 := pair_card 256

variable {q : ℕ} (p : Params q) (tries : ℕ)

abbrev Pair (q : ℕ) := Fin q × Fin q
abbrev Rows := Fin (2^p.tail) → Pair q

/-- Root, images, range, mix, fused and terminal, in that order.
All variable-size inputs use the verifier's trusted widths. -/
abbrev Message :=
  (Pair q × Pair q × (Fin p.vars → Fin q) × Fin q × Pair q) ⊕
  Rows p ⊕ Pair q ⊕ Fin q ⊕ (Fin q × Pair q) ⊕
  (Fin q × Rows p × Fin (tries+1))

abbrev Key := Fin (budget p) × Half × Message p tries

structure State where
  index : ℕ
  link : Half
  valid : Bool

def origin : State := ⟨0, 0, true⟩

def address (s : State) (msg : Message p tries) : Key p tries :=
  (⟨s.index % budget p, Nat.mod_lt _ (by unfold budget; omega)⟩, s.link, msg)

def fits (p : Params q) : Bool := decide (p.count ≤ 128 ∧ 2^p.tail ≤ 256)

/-- The accepted interval consists of whole blocks of size q^n.
An oversized draw has an empty interval. -/
def fitsDraw (q n : ℕ) (u : Half) : Bool :=
  decide (u.val < (2^256 / q^n) * q^n)

def step (q : ℕ) (s : State) (n : ℕ) (w : Word) : State :=
  ⟨s.index + 1, w.1, s.valid && fitsDraw q n w.2⟩

def pair (a : R q) : Pair q := (a.re, a.im)

variable [NeZero q]

def rows (a : List (R q)) : Rows p :=
  fun i => pair (a[i.val]?.getD 0)

def digit (q : ℕ) [NeZero q] (w : Word) (i : ℕ) : Fin q :=
  Fin.ofNat q (w.2.val / q^i)

def signIndex (w : Word) (i : ℕ) : Fin 4 :=
  if i < 128 then digit 4 w i else digit 4 (w.2,w.1) (i-128)

def signs (q : ℕ) [NeZero q] (w : Word) (n : ℕ) (i : ℕ) : R q :=
  if i < n then (FoldExtract.Sign.ofFin (signIndex w i)).val q else 0

/-- Root draws and all previously admitted terminal widths are unchanged. -/
theorem signs_short (w : Word) {n : ℕ} (hn : n ≤ 128) (i : ℕ) :
    signs q w n i = if i < n then (FoldExtract.Sign.ofFin (digit 4 w i)).val q else 0 := by
  by_cases hi : i < n
  · simp only [signs,signIndex,hi,lt_of_lt_of_le hi hn,↓reduceIte]
  · simp only [signs,hi,↓reduceIte]

def plan : Plan q State (Key p tries) Word where
  start cm r v op :=
    ⟨address p tries origin (.inl (pair cm, (r.pack, r.pos),
      (fun i => r.blocks[i.val]?.getD 0), v, pair op)),
      fun w => (signs q w p.count, ⟨1, w.1, fits p⟩)⟩
  bindImages s xs :=
    ⟨address p tries s (.inr (.inl (rows p xs))),
      fun w => ((digit q w 0,
        List.ofFn (fun i : Fin (p.tail+2) => digit q w (1+i.val)),
        List.ofFn (fun i : Fin 4 => digit q w (p.tail+3+i.val))),
        step q s (p.tail+7) w)⟩
  range s m :=
    ⟨address p tries s (.inr (.inr (.inl (m.linear, m.quadratic)))),
      fun w => (digit q w 0, step q s 1 w)⟩
  combine s a :=
    ⟨address p tries s (.inr (.inr (.inr (.inl a)))),
      fun w => ((digit q w 0, digit q w 1), step q s 2 w)⟩
  fused s m :=
    ⟨address p tries s (.inr (.inr (.inr (.inr (.inl (m.constant, m.quadratic, m.cubic)))))),
      fun w => (digit q w 0, step q s 1 w)⟩
  finish s w es k :=
    ⟨address p tries s (.inr (.inr (.inr (.inr (.inr (w, rows p es, Fin.ofNat (tries+1) k)))))),
      fun y => signs q y (2^p.tail)⟩
  valid := State.valid
  tries := tries

variable (H : Key p tries → Word)

private theorem shape (s : State) (ts : List (R q)) :
    (((plan p tries).oracle H).bindImages s ts).1.2.1.length = p.tail+2 ∧
      (((plan p tries).oracle H).bindImages s ts).1.2.2.length = 4 := by
  simp [Plan.oracle, plan, Draw.answer]

private theorem split_length (rs : List (Fin q)) (n : ℕ) (h : rs.length = n+2) :
    (Point.split rs).blocks.length = n := by
  match rs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => simpa [Point.split] using h

theorem drive_fits (f : ℕ → Fin q) (r : Point q) (hc : p.Covers)
    (hr : r.blocks.length = p.vars) :
    p.Fits r (p.drive ((plan p tries).oracle H) f r).1 := by
  let o := (plan p tries).oracle H
  refine ⟨hc, hr, ?_, ?_, ?_, ?_⟩
  · exact (shape p tries H _ _).1
  · exact (shape p tries H _ _).2
  · unfold Params.drive
    dsimp only
    rw [Oracle.range_length]
    exact (shape p tries H _ _).1
  · unfold Params.drive
    dsimp only
    exact split_length _ _ (o.fused_length _ _ _ _ _)

/-- A sufficient condition for honest sampling. No independence or
distribution hypothesis is used in the completeness argument. -/
def Good : Prop :=
  fits p = true ∧ ∀ x, fitsDraw q (p.tail+7) (H x).2 = true ∧
    fitsDraw q 1 (H x).2 = true ∧ fitsDraw q 2 (H x).2 = true

private theorem range_valid (hg : Good p tries H) (s : State) (rs : List (Fin q))
    (f : ℕ → Fin q) :
    (((plan p tries).oracle H).driveRange s rs f).2.valid = s.valid := by
  induction rs generalizing s f with
  | nil => rfl
  | cons t ts ih =>
    rw [Oracle.driveRange]
    dsimp only
    rw [ih]
    simp only [Plan.oracle, plan, Draw.answer, step, (hg.2 _).2.1, Bool.and_true]

private theorem fused_valid (hg : Good p tries H) (s : State) (n : ℕ)
    (w m a : ℕ → Fin q) :
    (((plan p tries).oracle H).driveFused s n w m a).2.valid = s.valid := by
  induction n generalizing s w m a with
  | zero => rfl
  | succ n ih =>
    rw [Oracle.driveFused]
    dsimp only
    rw [ih]
    simp only [Plan.oracle, plan, Draw.answer, step, (hg.2 _).2.1, Bool.and_true]

private theorem drive_valid (hg : Good p tries H) (f : ℕ → Fin q) (r : Point q) :
    (p.drive ((plan p tries).oracle H) f r).2.valid = true := by
  unfold Params.drive
  dsimp only
  rw [fused_valid p tries H hg]
  have combine (s : State) (a : Fin q) :
      (((plan p tries).oracle H).combine s a).2.valid = s.valid := by
    simp only [Plan.oracle, plan, Draw.answer, step, (hg.2 _).2.2, Bool.and_true]
  rw [combine, range_valid p tries H hg]
  simp only [Plan.oracle, plan, Draw.answer, step, (hg.2 _).1, hg.1, Bool.and_true]

/-- At the full centered coefficient cap, the first terminal attempt
always suffices once the field draws succeeded. -/
theorem honest (hg : Good p tries H) (hc : p.Covers) (ht : 0 < tries)
    (hcap : q/2 ≤ p.cap) (f : ℕ → Fin q) (r : Point q) (hr : r.blocks.length = p.vars) :
    ∃ bytes, Wire.openBytes? p ((plan p tries).oracle H) f r = some bytes ∧
      Wire.verifyOpeningBytes p ((plan p tries).oracle H)
        (p.commit f) r (Params.value f r) bytes = true := by
  let o := (plan p tries).oracle H
  have bound (a : Fin q) : Terminal.magnitude a ≤ p.cap := by
    unfold Terminal.magnitude
    omega
  have h : (Wire.openBytes? p o f r).isSome = true := by
    rw [Wire.openBytes_success, Params.open_success_iff]
    refine ⟨drive_fits p tries H f r hc hr, drive_valid p tries H hg f r, 0, ht, ?_⟩
    simp only [Params.within, Terminal.inBound, decide_eq_true_eq]
    exact ⟨bound _, bound _, bound _, bound _⟩
  obtain ⟨bytes, hbytes⟩ := Option.isSome_iff_exists.mp h
  exact ⟨bytes, hbytes, Wire.openBytes_correct p o f r _ hbytes⟩

open Quantum.Transcript.Reference

/-- The accepted frame has exactly 18 logical draws. The linking half
may vary arbitrarily with the ordered prefix. -/
theorem nonvacuous (link : Key params 1 → Half) :
    let h : Key params 1 → Word := fun x => (link x, 0)
    let d := plan params 1
    ∃ bytes, Wire.openBytes? params (d.oracle h) source point = some bytes ∧
      (verify params d (0,0) (params.commit source) point
        (Params.value source point) bytes).run h = true ∧
      (trace h (verify params d (0,0) (params.commit source) point
        (Params.value source point) bytes)).length = 18 := by
  let h : Key params 1 → Word := fun x => (link x, 0)
  have good : Good params 1 h := by
    refine ⟨by decide +kernel, fun x => ?_⟩
    change fitsDraw 13 (params.tail+7) 0 = true ∧
      fitsDraw 13 1 0 = true ∧ fitsDraw 13 2 0 = true
    decide +kernel
  obtain ⟨bytes, hb, hv⟩ := honest params 1 h good (by decide) (by decide)
    (by decide) source point rfl
  refine ⟨bytes, hb, ?_, ?_⟩
  · rw [run_verify]
    exact hv
  · exact trace_length_accept params (plan params 1) _ _ _ (0,0) _ h hv

end Cryptix.CertiAkita.OracleReplay.Tagged
