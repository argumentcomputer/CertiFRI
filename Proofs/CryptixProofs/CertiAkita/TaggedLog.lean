import CryptixProofs.CertiAkita.LinkedTrace

/-!
# Reading verifier messages and draws from the linked log

The views are total on arbitrary entries. Only the key contributes to
the current message. On accepted frames `logged` recovers the exact
ordered messages and scalar challenges from the tagged trace, including
the lengths and the successful interval checks of both loops.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Sumcheck

variable {q : ℕ} (p : Params q) (tries : ℕ)

abbrev Entry := Key p tries × Word

variable [NeZero q]

def cmView (e : Entry p tries) : R q :=
  match e.1.2.2 with
  | .inl (cm,_,_,_,_) => ⟨cm.1, cm.2⟩
  | _ => 0

def pointView (e : Entry p tries) : Point q :=
  match e.1.2.2 with
  | .inl (_,xy,rs,_,_) => ⟨xy.1, xy.2, List.ofFn rs⟩
  | _ => ⟨0,0,[]⟩

def valueView (e : Entry p tries) : Fin q :=
  match e.1.2.2 with
  | .inl (_,_,_,v,_) => v
  | _ => 0

private theorem point_code (r : Point q) (h : r.blocks.length = p.vars) :
    (⟨r.pack,r.pos,List.ofFn (fun i : Fin p.vars => r.blocks[i.val]?.getD 0)⟩ :
      Point q) = r := by
  have blocks : List.ofFn (fun i : Fin p.vars => r.blocks[i.val]?.getD 0) = r.blocks := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans h.symm
    · intro i _ hi
      rw [List.getElem_ofFn]
      simp only [List.getElem?_eq_getElem hi, Option.getD_some]
  rw [blocks]

def openingView (e : Entry p tries) : R q :=
  match e.1.2.2 with
  | .inl (_,_,_,_,op) => ⟨op.1, op.2⟩
  | _ => 0

def rootView (e : Entry p tries) : ℕ → R q := signs q e.2 p.count

def imagesView (e : Entry p tries) : Rows p :=
  match e.1.2.2 with
  | .inr (.inl xs) => xs
  | _ => fun _ => (0,0)

def alphaView (e : Entry p tries) : Fin q := digit q e.2 0

def tau0View (e : Entry p tries) : List (Fin q) :=
  List.ofFn (fun i : Fin (p.tail+2) => digit q e.2 (1+i.val))

def tau1View (e : Entry p tries) : List (Fin q) :=
  List.ofFn (fun i : Fin 4 => digit q e.2 (p.tail+3+i.val))

def claimView (e : Entry p tries) : Fin q :=
  match e.1.2.2 with
  | .inr (.inr (.inr (.inl c))) => c
  | _ => 0

def zetaView (e : Entry p tries) : Fin q := digit q e.2 0

def gammaView (e : Entry p tries) : Fin q := digit q e.2 1

private def rangeMessage (x : Key p tries) : RangeMsg q :=
  match x.2.2 with
  | .inr (.inr (.inl (a,b))) => ⟨a,b⟩
  | _ => ⟨0,0⟩

private def fusedMessage (x : Key p tries) : FusedMsg q :=
  match x.2.2 with
  | .inr (.inr (.inr (.inr (.inl (a,b,c))))) => ⟨a,b,c⟩
  | _ => ⟨0,0,0⟩

def rangeView (e : Entry p tries) : RangeMsg q × Fin q :=
  (rangeMessage p tries e.1, digit q e.2 0)

def fusedView (e : Entry p tries) : FusedMsg q × Fin q :=
  (fusedMessage p tries e.1, digit q e.2 0)

theorem rangeView_split (e : Entry p tries) :
    rangeView p tries e = ((rangeView p tries (e.1,(0,0))).1, digit q e.2 0) := rfl

theorem fusedView_split (e : Entry p tries) :
    fusedView p tries e = ((fusedView p tries (e.1,(0,0))).1, digit q e.2 0) := rfl

variable (H : Key p tries → Word)

private def record (x : Key p tries) : Entry p tries := (x,H x)

omit [NeZero q] in
private theorem round_log {M : Type} (next : RoundDraw p tries M)
    (view : Entry p tries → M × Fin q)
    (read : ∀ s m, view (record p tries H (next s m).key) =
      (m, ((next s m).answer H).1))
    (valid : ∀ s m, ((next s m).answer H).2.valid =
      (s.valid && fitsDraw q 1 (H (next s m).key).2))
    (s : State) (msgs : List M) :
    let t := Oracle.replayRounds (fun st m => (next st m).answer H) s msgs
    let log := (roundKeys next H s msgs).map (record p tries H)
    t.2.valid = true →
      s.valid = true ∧ log.map view = msgs.zip t.1 ∧
      (∀ e ∈ log, fitsDraw q 1 e.2.2 = true) ∧
      log.length = msgs.length ∧ t.1.length = msgs.length := by
  induction msgs generalizing s with
  | nil =>
    intro t log h
    exact ⟨h, rfl, fun _ he => False.elim (List.not_mem_nil he), rfl, rfl⟩
  | cons m ms ih =>
    simp only [Oracle.replayRounds, roundKeys, List.map_cons, List.zip_cons_cons,
      List.length_cons]
    intro h
    obtain ⟨ok, pairs, draws, llen, tlen⟩ := ih ((next s m).answer H).2 h
    rw [valid, Bool.and_eq_true] at ok
    refine ⟨ok.1, ?_, ?_, congrArg Nat.succ llen, congrArg Nat.succ tlen⟩
    · rw [read, pairs]
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ok.2
      · exact draws e hmem

private theorem digits {M : Type} (next : RoundDraw p tries M)
    (read : ∀ s m, digit q (H (next s m).key) 0 = ((next s m).answer H).1)
    (s : State) (msgs : List M) :
    ((roundKeys next H s msgs).map (record p tries H)).map (fun e => digit q e.2 0) =
      (Oracle.replayRounds (fun st m => (next st m).answer H) s msgs).1 := by
  induction msgs generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [Oracle.replayRounds, roundKeys, List.map_cons, ih]
    exact congrArg (· :: _) (read s m)

private theorem unpack (rs : List (Fin q)) (h : 2 ≤ rs.length) :
    (Point.split rs).coords = rs := by
  match rs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => rfl

variable (cm : R q) (r : Point q) (v : Fin q) (y0 : Word) (bytes : ByteArray)
  (a : Opening q)

theorem logged
    (he : Wire.encodeOpening p ((plan p tries).oracle H) a = some bytes)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true) :
    let t := (Params.replay ((plan p tries).oracle H) cm r v a.proof).1
    ∃ root images mix last : Entry p tries, ∃ ranges fused : List (Entry p tries),
      trace H (verify p (plan p tries) y0 cm r v bytes) =
        [root,images] ++ ranges ++ [mix] ++ fused ++ [last] ∧
      ranges.map (rangeView p tries) = a.proof.range.zip t.virt ∧
      fused.map (fusedView p tries) = a.proof.fused.zip t.finalPoint.coords ∧
      (∀ e ∈ ranges ++ fused, fitsDraw q 1 e.2.2 = true) ∧
      openingView p tries root = a.proof.opening ∧ rootView p tries root = t.root ∧
      imagesView p tries images = rows p a.proof.images ∧
      alphaView p tries images = t.alpha ∧ tau0View p tries images = t.tau0 ∧
      tau1View p tries images = t.tau1 ∧ claimView p tries mix = a.proof.sClaim ∧
      zetaView p tries mix = t.zetaBin ∧ gammaView p tries mix = t.gamma ∧
      ranges.length = p.tail+2 ∧ fused.length = p.tail+2 ∧
      fitsDraw q 2 mix.2.2 = true ∧ ranges.map (fun e => digit q e.2 0) = t.virt ∧
      t.finalPoint.coords.length = p.tail+2 ∧
      cmView p tries root = cm ∧ pointView p tries root = r ∧ valueView p tries root = v ∧
      fitsDraw q (p.tail+7) images.2.2 = true := by
  let d := plan p tries
  let π := a.proof
  let start := d.start cm r v π.opening
  let imgs := d.bindImages (start.answer H).2 π.images
  let st := (imgs.answer H).2
  let vr := Oracle.replayRounds (d.oracle H).range st π.range
  let mix := d.combine vr.2 π.sClaim
  let final := Oracle.replayRounds (d.oracle H).fused (mix.answer H).2 π.fused
  let put := record p tries H
  have guard : (a.nonce < d.tries ∧ p.sized r a.proof = true) ∧ final.2.valid = true := by
    unfold Params.verifyOpening at ha
    dsimp only at ha
    split at ha
    · next h => exact ⟨h, (Bool.and_eq_true_iff.mp ha).1⟩
    · contradiction
  have hs := guard.1.2
  simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at hs
  have lr : π.range.length = p.tail+2 := hs.1.1.1.2
  have lf : π.fused.length = p.tail+2 := hs.1.1.2
  obtain ⟨mix_ok, fused_eq, good_fused, fl, clen⟩ :=
    round_log p tries H d.fused (fusedView p tries) (fun _ _ => rfl) (fun _ _ => rfl)
      (mix.answer H).2 π.fused guard.2
  have vr_ok : vr.2.valid = true := (Bool.and_eq_true_iff.mp mix_ok).1
  obtain ⟨images_ok, range_eq, good_range, rl, _⟩ :=
    round_log p tries H d.range (rangeView p tries) (fun _ _ => rfl) (fun _ _ => rfl)
      st π.range vr_ok
  have hlen : final.1.length = p.tail+2 := clen.trans lf
  have hcoords := unpack final.1 (by omega)
  refine ⟨put start.key, put imgs.key, put mix.key, put (terminalKey d cm r v a H),
    (roundKeys d.range H st π.range).map put,
    (roundKeys d.fused H (mix.answer H).2 π.fused).map put, ?_, range_eq, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rl.trans lr, fl.trans lf,
    (Bool.and_eq_true_iff.mp mix_ok).2,
    digits p tries H d.range (fun _ _ => rfl) st π.range,
    (congrArg List.length hcoords).trans hlen, rfl, point_code p r hs.1.1.1.1, rfl,
    (Bool.and_eq_true_iff.mp images_ok).2⟩
  · unfold verify
    rw [(admitted_iff p d r y0 H bytes a).mpr ⟨he, guard.1⟩]
    change trace H (body p d cm r v a) = _
    rw [trace_body, keys]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl
  · change _ = π.fused.zip (Point.split final.1).coords
    rw [hcoords]
    exact fused_eq
  · intro e h
    exact (List.mem_append.mp h).elim (good_range e) (good_fused e)

end Cryptix.CertiAkita.OracleReplay.Tagged
