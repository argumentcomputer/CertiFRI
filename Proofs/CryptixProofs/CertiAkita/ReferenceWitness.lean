import CryptixProofs.CertiAkita.ReferenceSetup
import CryptixProofs.CertiAkita.TranscriptBinding
import CryptixProofs.CertiAkita.BindingReduction
import Cryptix.CertiAkita.FusedTree

/-!
# An accepted frame for the cap-one terminal profile

Use the canonical all-zero messages and the zero public evaluation at
the origin. The verification argument works for arbitrary challenge
values of the right dimensions. The explicit oracle witnesses successful
interval checks without an assumption about their distribution.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

open Sumcheck

section Zeros

variable {q : ℕ} [NeZero q]

private theorem mle_null (rs : List (Fin q)) : mle rs (fun _ => 0) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hb : bindBit r (fun _ => 0) = fun _ => 0 := by
      funext i
      simp [bindBit, lerp]
    rw [mle, hb]
    exact ih

private theorem range_null (ts rs : List (Fin q)) (len : ts.length = rs.length) :
    checkRange ts rs (List.replicate rs.length ⟨0,0⟩) 0 0 = true := by
  induction rs generalizing ts with
  | nil =>
    have : ts = [] := List.eq_nil_of_length_eq_zero len
    simp [this, checkRange]
  | cons r rs ih =>
    cases ts with
    | nil => simp at len
    | cons t ts =>
      have h : (RangeMsg.mk 0 0).next t r 0 = 0 := by unfold RangeMsg.next; grind only
      rw [List.length_cons, List.replicate_succ, checkRange, h]
      exact ih _ (Nat.succ.inj len)

private theorem fused_null (rs : List (Fin q)) (m a : Fin q) :
    checkFused rs (List.replicate rs.length ⟨0,0,0⟩) 0 0 m a = true := by
  induction rs with
  | nil => simp [checkFused, mapped]
  | cons r rs ih =>
    have h : (FusedMsg.mk 0 0 0).next r 0 = 0 := by unfold FusedMsg.next; grind only
    rw [List.length_cons, List.replicate_succ, checkFused, h]
    exact ih

private theorem target_null (α : Fin q) : Params.target 0 0 0 α = fun _ => 0 := by
  funext i
  unfold Params.target
  split <;> simp [R.eval]

private theorem images_null (setup : ℕ → Fin q) (n : ℕ) :
    Terminal.images setup (fun _ => 0) n = List.replicate (2^n) 0 := by
  have h : Terminal.image setup 0 0 = 0 := by
    apply R.ext <;> simp [Terminal.image]
  change ((List.range (2^n)).map fun _ => Terminal.image setup 0 0) = _
  simp [h]

private theorem partials_null (pos : Fin q) (n : ℕ) :
    Terminal.partials (fun _ => 0) pos n = List.replicate (2^n) 0 := by
  have h : Terminal.project pos 0 0 = 0 := by
    apply R.ext <;> simp [Terminal.project, R.scale]
  change ((List.range (2^n)).map fun _ => Terminal.project pos 0 0) = _
  simp [h]

private theorem weighted_null (c : ℕ → R q) (n : ℕ) :
    Terminal.weighted c (List.replicate n 0) = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h : Terminal.weighted c (List.replicate (n+1) 0) =
        c 0 * 0 + Terminal.weighted (fun i => c (i+1)) (List.replicate n 0) := by
      simp [Terminal.weighted, List.replicate_succ, List.mapIdx_cons]
    rw [h, ih]
    apply R.ext <;> simp

private def zeros (p : Params q) : Proof q :=
  ⟨0, List.replicate (2^p.tail) 0, List.replicate (p.tail+2) ⟨0,0⟩, 0,
    List.replicate (p.tail+2) ⟨0,0,0⟩, 0, ⟨List.replicate (2^p.tail) 0, 0, 0⟩⟩

private theorem verify_null (p : Params q) (r : Point q) (c : Coins q)
    (hf : p.Fits r c) : p.verify 0 r 0 c (zeros p) = true := by
  have fits : p.Fits r c := hf
  obtain ⟨_, _, ht, _, hr, hlast⟩ := hf
  rw [Params.verify]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fits, ?_⟩, ?_⟩, ?_⟩
  · change checkRange _ _ (List.replicate (p.tail+2) ⟨0,0⟩) 0 0 = true
    rw [← hr]
    exact range_null _ _ (ht.trans hr.symm)
  · have hc : c.finalPoint.coords.length = p.tail+2 := by simp [Point.coords, hlast]
    unfold Params.verifyFused
    simp only [zeros, target_null, mle_null, Fin.mul_zero, Fin.add_zero]
    rw [← hc]
    exact fused_null _ _ _
  · rw [Terminal.verify_iff]
    have hm : Terminal.magnitude (0 : Fin q) ≤ p.cap := Nat.zero_le _
    simp only [zeros, List.length_replicate, hlast, R.zero_re, R.zero_im, weighted_null]
    refine ⟨trivial, trivial, hm, hm, hm, hm, ?_, ?_, ?_⟩
    · apply R.ext <;> simp [Terminal.image]
    · apply R.ext <;> simp [Terminal.project, R.scale]
    · rw [← hlast, ← partials_null c.finalPoint.pos, Terminal.recover_eq, mle_null]

omit [NeZero q] in
private theorem loop_ok {M : Type} (next : State → M → Fin q × State)
    (preserve : ∀ s m, (next s m).2.valid = s.valid) (s : State) (msgs : List M) :
    let t := Oracle.replayRounds next s msgs
    t.1.length = msgs.length ∧ t.2.valid = s.valid := by
  induction msgs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    have ⟨hl, hv⟩ := ih (next s m).2
    exact ⟨congrArg Nat.succ hl, hv.trans (preserve s m)⟩

private theorem split_ok (rs : List (Fin q)) (n : ℕ) (h : rs.length = n+2) :
    (Point.split rs).blocks.length = n := by
  match rs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => simpa [Point.split] using h

private theorem valid_shape (p : Params q) (r : Point q) (hr : r.blocks.length = p.vars) :
    p.sized r (zeros p) = true := by
  simp [Params.sized, zeros, hr]

private theorem replay_null (p : Params q) (H : Key p 1 → Word)
    (hg : Good p 1 H) (hc : p.Covers) (r : Point q) (hr : r.blocks.length = p.vars) :
    let t := Params.replay ((plan p 1).oracle H) 0 r 0 (zeros p)
    p.Fits r t.1 ∧ t.2.valid = true := by
  let o := (plan p 1).oracle H
  let π := zeros p
  let st := (o.start 0 r 0 π.opening).2
  let b := o.bindImages st π.images
  let vr := Oracle.replayRounds o.range b.2 π.range
  let mix := o.combine vr.2 π.sClaim
  let final := Oracle.replayRounds o.fused mix.2 π.fused
  have images_valid : b.2.valid = true := by
    simp only [b, st, o, Plan.oracle, plan, Draw.answer, step, hg.1, (hg.2 _).1, Bool.and_true]
  have shape (s : State) (ts : List (R q)) :
      (o.bindImages s ts).1.2.1.length = p.tail+2 ∧ (o.bindImages s ts).1.2.2.length = 4 := by
    simp [o, Plan.oracle, plan, Draw.answer]
  have rng (s : State) (m : RangeMsg q) : (o.range s m).2.valid = s.valid := by
    simp only [o, Plan.oracle, plan, Draw.answer, step, (hg.2 _).2.1, Bool.and_true]
  have fusion (s : State) (m : FusedMsg q) : (o.fused s m).2.valid = s.valid := by
    simp only [o, Plan.oracle, plan, Draw.answer, step, (hg.2 _).2.1, Bool.and_true]
  have mix_ok : mix.2.valid = vr.2.valid := by
    simp only [mix, o, Plan.oracle, plan, Draw.answer, step, (hg.2 _).2.2, Bool.and_true]
  have ⟨lr, range_ok⟩ := loop_ok o.range rng b.2 π.range
  have ⟨lf, fused_ok⟩ := loop_ok o.fused fusion mix.2 π.fused
  exact ⟨⟨hc, hr, (shape st π.images).1, (shape st π.images).2,
    lr.trans List.length_replicate, split_ok final.1 p.tail (lf.trans List.length_replicate)⟩,
    fused_ok.trans (mix_ok.trans (range_ok.trans images_valid))⟩

private def emptyTable (st : TerminalExtract.Statement q) : TerminalExtract.Opening st :=
  ⟨fun _ => (0,0), fun _ => .one⟩

private theorem empty_table (st : TerminalExtract.Statement q) :
    (emptyTable st).table = fun _ => 0 := by
  funext k
  let x := FoldExtract.extend (n := st.params.count) (fun _ => (0 : R q)) (k/2/2)
  change (if k % 2 = 0 then (if k/2 % 2 = 0 then x else x).re
          else (if k/2 % 2 = 0 then x else x).im) = 0
  have hx : x = 0 := by simp [x, FoldExtract.extend]
  simp [hx]

private theorem empty_limit (st : TerminalExtract.Statement q)
    (half : Fin q) (hh : half+half = 1) :
    TerminalExtract.BlockBound st .one (0,0) := by
  refine ⟨⟨_, FoldExtract.Sign.inverse_delta half hh .one⟩,
    FoldExtract.Sign.delta_norm .one, ?_, ?_⟩ <;>
    simp [FoldExtract.Small, Terminal.magnitude]

end Zeros

/-- One admitted key domain and one terminal attempt. -/
def zeroOracle : Key params 1 → Word := fun _ => (0,0)

def point : Point modulus := ⟨0,0,[0]⟩

def opening : Opening modulus := ⟨0, zeros params⟩

def oracle := (plan params 1).oracle zeroOracle

/-- Compute the canonical bytes directly from the explicit typed opening. -/
def bytes : ByteArray := (Wire.encodeOpening params oracle opening).getD .empty

theorem dimensions : params.tail = 8 ∧ budget params = 24 := by decide +kernel

theorem encoded : Wire.encodeOpening params oracle opening = some bytes := by
  have good : Wire.Valid params opening.proof := by
    simp [Wire.Valid, opening, zeros]
  obtain ⟨raw, hraw⟩ := (Wire.encode_exists params opening.proof).mpr good
  have hn : opening.nonce < oracle.tries := Nat.zero_lt_one
  unfold bytes Wire.encodeOpening
  rw [dite_eq_left hn, hraw]
  rfl

theorem decoded : Wire.decodeOpening params oracle bytes = some opening :=
  Wire.decode_encode_opening params oracle opening bytes encoded

theorem byte_count : bytes.size = 3247 := by
  have h := decoded
  unfold Wire.decodeOpening at h
  split at h
  · next hs =>
    rw [hs]
    decide +kernel
  · cases h

private theorem good : Good params 1 zeroOracle := by
  refine ⟨by decide +kernel, fun _ => ?_⟩
  change fitsDraw modulus (params.tail+7) 0 = true ∧
    fitsDraw modulus 1 0 = true ∧ fitsDraw modulus 2 0 = true
  decide +kernel

private theorem replayed :
    let t := Params.replay oracle 0 point 0 opening.proof
    params.Fits point t.1 ∧ t.2.valid = true :=
  replay_null params zeroOracle good (by decide) point rfl

theorem typed : params.verifyOpening oracle 0 point 0 opening = true := by
  have guard : opening.nonce < oracle.tries ∧ params.sized point opening.proof = true :=
    ⟨Nat.zero_lt_one, valid_shape params point rfl⟩
  unfold Params.verifyOpening
  dsimp only
  rw [ite_eq_left guard, Bool.and_eq_true]
  exact ⟨replayed.2, verify_null params point _ replayed.1⟩

theorem accepted : Wire.verifyOpeningBytes params oracle 0 point 0 bytes = true :=
  (Wire.verifyOpeningBytes_iff ..).mpr ⟨opening, encoded, typed⟩

theorem run_accepted :
    (verify params (plan params 1) (0,0) 0 point 0 bytes).run zeroOracle = true := by
  rw [run_verify]
  exact accepted

theorem exact_calls :
    (trace zeroOracle (verify params (plan params 1) (0,0) 0 point 0 bytes)).length = 24 :=
  (trace_length_accept params (plan params 1) 0 point 0 (0,0) bytes zeroOracle accepted).trans
    dimensions.2

/-- The terminal statement is obtained by replaying these same bytes'
canonical opening against the tagged oracle. -/
def terminal := terminalStatement params 1 zeroOracle 0 point 0 opening

def witness : TerminalExtract.Opening terminal := emptyTable terminal

theorem witness_table : witness.table = fun _ => 0 := empty_table terminal

/-- The scaled coefficient limits use the original cap of one. -/
theorem witness_valid : TerminalExtract.WeakOpening terminal witness := by
  have size : terminal.r.blocks.length = params.tail := replayed.1.2.2.2.2.2
  unfold TerminalExtract.WeakOpening
  rw [witness_table, images_null, partials_null, mle_null, size]
  exact ⟨rfl, rfl, rfl, fun _ => empty_limit terminal 65536 (by decide)⟩

/-- At the replayed position zero, this terminal determinant is −5. -/
theorem terminal_unit :
    (⟨26214,0⟩ : R modulus) * TerminalExtract.determinant terminal = ⟨1,0⟩ := by
  have hpos : terminal.r.pos = 0 := rfl
  rw [TerminalExtract.determinant, hpos, show R.pair terminal.setup 0 = ⟨1,0⟩ from rfl,
    show R.pair terminal.setup 1 = ⟨5,0⟩ from rfl]
  decide +kernel

/-- Non-vacuity of the checked frame together with a weak opening for
its actual terminal table, under one explicitly specified oracle. -/
theorem nonvacuous :
    Wire.encodeOpening params oracle opening = some bytes ∧
    Wire.decodeOpening params oracle bytes = some opening ∧
    bytes.size = 3247 ∧
    Wire.verifyOpeningBytes params oracle 0 point 0 bytes = true ∧
    (verify params (plan params 1) (0,0) 0 point 0 bytes).run zeroOracle = true ∧
    (trace zeroOracle (verify params (plan params 1) (0,0) 0 point 0 bytes)).length = 24 ∧
    TerminalExtract.WeakOpening (terminalStatement params 1 zeroOracle 0 point 0 opening)
      witness :=
  ⟨encoded, decoded, byte_count, accepted, run_accepted, exact_calls, witness_valid⟩

def zeroFrame : Qrom.Frame modulus := ⟨0,point,0,bytes⟩

/-- The same accepted frame satisfies the conclusion on its actual
terminal opening, including the unbatched relation at every scalar. -/
theorem has_successor : successor params 1 zeroFrame opening zeroOracle := by
  refine ⟨fun _ => 0, ⟨witness,witness_valid,witness_table⟩, ?_⟩
  let d := CoinsAt params 1 zeroOracle zeroFrame opening
  refine ⟨by simp [mapped], by simp [mapped], ?_, ?_, ?_⟩
  · intro j hj a
    change params.row point d.root a j (fun _ => 0) = Params.target 0 0 0 a j
    have eq := (params.batch_linear point d.root a (FusedTree.bits modulus 4 j)).zero
    unfold Params.batch at eq
    rw [FusedTree.select 4 j (by omega)] at eq
    rw [target_null]
    exact eq
  · change (0 : Fin modulus) = mappedTerm d.virt (fun _ => 0)
    simp [mappedTerm,mapped,mle_null]
  · exact (mle_null d.finalPoint.coords).symm

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
