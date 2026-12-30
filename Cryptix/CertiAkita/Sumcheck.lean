import Cryptix.CertiAkita.Basic

/-!
# Akita's range and fused sum-checks

The interactive prover uses the previous challenges to fold the tables.
Each round function computes the message before the next challenge is
available. Each verifier consumes exactly one message per challenge.

Stage 1 uses the equality-factored quadratic of §3.5 for range base four.
Stage 2 uses the compressed cubic of Fig. 2 for (125). The caller supplies
the batched row and the combined range and binary weights.
-/

namespace Cryptix.CertiAkita.Sumcheck

variable {q : Nat} [NeZero q]

/-! ## Stage 1 - the range predicate on the mapped table -/

/-- The two transmitted coefficients of the quadratic after factoring out equality. -/
structure RangeMsg (q : Nat) where
  linear : Fin q
  quadratic : Fin q
  deriving Repr, DecidableEq

/-- Recover the constant coefficient from the equality-weighted endpoints. -/
def RangeMsg.next (msg : RangeMsg q) (tau r target : Fin q) : Fin q :=
  let constant := target - tau * (msg.linear + msg.quadratic)
  constant + r * (msg.linear + r * msg.quadratic)

theorem RangeMsg.endpoints (msg : RangeMsg q) (tau target : Fin q) :
    lerp tau (msg.next tau 0 target) (msg.next tau 1 target) = target := by
  unfold lerp RangeMsg.next
  grind only

/-- Interpolate each pair in the table `s`, then apply `X * (X - 2)`.
The remaining equality weights combine the coefficients of these quadratics. -/
def rangeRound (tauTail : List (Fin q)) (s : Nat → Fin q) : RangeMsg q :=
  let d := fun i => s (2*i+1) - s (2*i)
  ⟨mle tauTail (fun i => d i * (2 * s (2*i) - 2)),
   mle tauTail (fun i => d i * d i)⟩

def proveRange : List (Fin q) → List (Fin q) → (Nat → Fin q) → List (RangeMsg q)
  | _ :: ts, r :: rs, s => rangeRound ts s :: proveRange ts rs (bindBit r s)
  | _, _, _ => []

/-- `sClaim` is the final evaluation of the multilinear extension of the
mapped Boolean values. Stage 2 links it to the original witness. -/
def checkRange : List (Fin q) → List (Fin q) → List (RangeMsg q) → Fin q → Fin q → Bool
  | [], [], [], target, sClaim => target == sClaim * (sClaim - 2)
  | t :: ts, r :: rs, msg :: msgs, target, sClaim =>
    checkRange ts rs msgs (msg.next t r target) sClaim
  | _, _, _, _, _ => false

private theorem rangeNext_mle (ts : List (Fin q)) (t r : Fin q) (l b p : Nat → Fin q) :
    (RangeMsg.mk (mle ts l) (mle ts b)).next t r (mle ts p) =
    mle ts (fun i => (RangeMsg.mk (l i) (b i)).next t r (p i)) := by
  induction ts generalizing l b p with
  | nil => rfl
  | cons u us ih =>
    simp only [mle, ih]
    apply congrArg (mle us)
    funext i
    unfold RangeMsg.next bindBit lerp
    grind only

/-- An honest compressed round reduces the target to the same predicate
applied to the folded table, for every challenge and equality weight. -/
theorem rangeRound_next (ts : List (Fin q)) (t r : Fin q) (s : Nat → Fin q) :
    (rangeRound ts s).next t r (mle (t :: ts) (fun i => s i * (s i - 2))) =
    mle ts (fun i => bindBit r s i * (bindBit r s i - 2)) := by
  simp only [rangeRound, mle, rangeNext_mle]
  apply congrArg (mle ts)
  funext i
  unfold RangeMsg.next bindBit lerp
  grind only

theorem checkRange_complete (tau rs : List (Fin q)) (s : Nat → Fin q)
    (h : tau.length = rs.length) :
    checkRange tau rs (proveRange tau rs s)
      (mle tau (fun i => s i * (s i - 2))) (mle rs s) = true := by
  induction tau generalizing rs s with
  | nil => cases rs <;> simp_all [proveRange, checkRange, mle]
  | cons t ts ih =>
    cases rs with
    | nil => simp at h
    | cons r rs =>
      rw [proveRange, checkRange, rangeRound_next]
      exact ih rs (bindBit r s) (by simpa using h)

theorem checkRange_lengths (tau rs : List (Fin q)) (msgs : List (RangeMsg q))
    (target sClaim : Fin q) (h : checkRange tau rs msgs target sClaim = true) :
    tau.length = rs.length ∧ msgs.length = rs.length := by
  induction tau generalizing rs msgs target with
  | nil => cases rs <;> cases msgs <;> simp_all [checkRange]
  | cons t ts ih =>
    cases rs <;> cases msgs <;> simp [checkRange] at h ⊢
    exact ih _ _ _ h

/-! ## Stage 2 - the fused relation and mapped-witness check -/

/-- The linear coefficient is omitted. -/
structure FusedMsg (q : Nat) where
  constant : Fin q
  quadratic : Fin q
  cubic : Fin q
  deriving Repr, DecidableEq

def FusedMsg.next (msg : FusedMsg q) (r target : Fin q) : Fin q :=
  let linear := target - 2 * msg.constant - msg.quadratic - msg.cubic
  msg.constant + r * (linear + r * (msg.quadratic + r * msg.cubic))

theorem FusedMsg.endpoints (msg : FusedMsg q) (target : Fin q) :
    msg.next 0 target + msg.next 1 target = target := by
  unfold FusedMsg.next
  grind only

/-- Coefficients of the cubic after linear interpolation in each of the
witness, public row and mapped-witness weight tables. -/
def fusedRound (nTail : Nat) (w m a : Nat → Fin q) : FusedMsg q :=
  let dw := fun i => w (2*i+1) - w (2*i)
  let dm := fun i => m (2*i+1) - m (2*i)
  let da := fun i => a (2*i+1) - a (2*i)
  ⟨cubeSum nTail (fun i => w (2*i) * m (2*i) + a (2*i) * mapped (w (2*i))),
   cubeSum nTail (fun i => dw i * dm i + a (2*i) * dw i * dw i +
                             da i * dw i * (2 * w (2*i) + 1)),
   cubeSum nTail (fun i => da i * dw i * dw i)⟩

def proveFused : List (Fin q) → (Nat → Fin q) → (Nat → Fin q) → (Nat → Fin q) → List (FusedMsg q)
  | [], _, _, _ => []
  | r :: rs, w, m, a =>
    fusedRound rs.length w m a :: proveFused rs (bindBit r w) (bindBit r m) (bindBit r a)

/-- The verifier evaluates the two public tables itself. The witness
evaluation becomes the successor's opening claim. -/
def checkFused : List (Fin q) → List (FusedMsg q) → Fin q → Fin q → Fin q → Fin q → Bool
  | [], [], target, w, m, a => target == w * m + a * mapped w
  | r :: rs, msg :: msgs, target, w, m, a => checkFused rs msgs (msg.next r target) w m a
  | _, _, _, _, _, _ => false

private theorem fusedNext_sum (n : Nat) (r : Fin q) (c b d p : Nat → Fin q) :
    (FusedMsg.mk (cubeSum n c) (cubeSum n b) (cubeSum n d)).next r (cubeSum n p) =
    cubeSum n (fun i => (FusedMsg.mk (c i) (b i) (d i)).next r (p i)) := by
  induction n generalizing c b d p with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    apply congrArg (cubeSum n)
    funext i
    unfold FusedMsg.next
    grind only

theorem fusedRound_next (n : Nat) (r : Fin q) (w m a : Nat → Fin q) :
    (fusedRound n w m a).next r
      (cubeSum (n+1) (fun i => w i * m i + a i * mapped (w i))) =
    cubeSum n (fun i => bindBit r w i * bindBit r m i +
      bindBit r a i * mapped (bindBit r w i)) := by
  simp only [fusedRound, cubeSum, fusedNext_sum]
  apply congrArg (cubeSum n)
  funext i
  unfold FusedMsg.next bindBit lerp mapped
  grind only

theorem checkFused_complete (rs : List (Fin q)) (w m a : Nat → Fin q) :
    checkFused rs (proveFused rs w m a)
      (cubeSum rs.length (fun i => w i * m i + a i * mapped (w i)))
      (mle rs w) (mle rs m) (mle rs a) = true := by
  induction rs generalizing w m a with
  | nil => simp [proveFused, checkFused, mle, cubeSum]
  | cons r rs ih =>
    rw [proveFused, checkFused, List.length_cons, fusedRound_next]
    exact ih (bindBit r w) (bindBit r m) (bindBit r a)

theorem checkFused_length (rs : List (Fin q)) (msgs : List (FusedMsg q))
    (target w m a : Fin q) (h : checkFused rs msgs target w m a = true) :
    msgs.length = rs.length := by
  induction rs generalizing msgs target with
  | nil => cases msgs <;> simp_all [checkFused]
  | cons r rs ih =>
    cases msgs <;> simp [checkFused] at h ⊢
    exact ih _ _ h

end Cryptix.CertiAkita.Sumcheck
