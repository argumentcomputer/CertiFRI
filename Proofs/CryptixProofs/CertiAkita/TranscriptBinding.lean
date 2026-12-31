import CryptixProofs.CertiAkita.TaggedLog

/-!
# What an accepted tagged trace determines

For a fixed setup, nonce budget and oracle, two byte frames producing
the same accepted trace have equal public inputs and prover messages
through the last query. The remaining two response elements follow
under the explicit terminal determinant condition. Canonical encoding
then implies equality of the two input byte strings.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ}

/-- Exactly the prover data fixed before the last response. -/
structure SamePrefix (a b : Opening q) : Prop where
  nonce : a.nonce = b.nonce
  opening : a.proof.opening = b.proof.opening
  images : a.proof.images = b.proof.images
  range : a.proof.range = b.proof.range
  sClaim : a.proof.sClaim = b.proof.sClaim
  fused : a.proof.fused = b.proof.fused
  wClaim : a.proof.wClaim = b.proof.wClaim
  partials : a.proof.terminal.partials = b.proof.terminal.partials

private theorem split_log {E : Type} {s i m z s' i' m' z' : E}
    {us vs us' vs' : List E}
    (h : [s,i] ++ us ++ [m] ++ vs ++ [z] = [s',i'] ++ us' ++ [m'] ++ vs' ++ [z'])
    (hu : us.length = us'.length) (hv : vs.length = vs'.length) :
    s = s' ∧ i = i' ∧ us = us' ∧ m = m' ∧ vs = vs' ∧ z = z' := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at h
  have ⟨hs, hi, rest⟩ := h
  have ⟨hus, rest'⟩ := List.append_inj rest hu
  have ⟨hm, rest''⟩ := List.cons.inj rest'
  have ⟨hvs, hz⟩ := List.append_inj rest'' hv
  exact ⟨hs, hi, hus, hm, hvs, (List.cons.inj hz).1⟩

private theorem zip_left {A B : Type} {xs ys : List A} {as bs : List B}
    (eq : xs.zip as = ys.zip bs) (hx : xs.length ≤ as.length) (hy : ys.length ≤ bs.length) :
    xs = ys := by
  rw [← List.map_fst_zip hx, ← List.map_fst_zip hy, eq]

variable [NeZero q] (p : Params q) (tries : ℕ)

private theorem rows_injective {xs ys : List (R q)} (hx : xs.length = 2^p.tail)
    (hy : ys.length = 2^p.tail) (he : rows p xs = rows p ys) : xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  have h := congrFun he ⟨i, hi.trans_eq hx⟩
  simp only [rows, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some, pair, Prod.mk.injEq] at h
  exact R.ext h.1 h.2

/-- Terminal metadata, independent of the answer to the final query. -/
def finishView (x : Key p tries) : Fin q × Rows p × ℕ :=
  match x.2.2 with
  | .inr (.inr (.inr (.inr (.inr (v,es,k))))) => (v, es, k.val)
  | _ => (0, fun _ => (0,0), 0)

variable (H : Key p tries → Word)

private theorem sized {cm : R q} {r : Point q} {v : Fin q} {a : Opening q}
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true) :
    a.nonce < tries ∧ Wire.Valid p a.proof := by
  unfold Params.verifyOpening at ha
  dsimp only at ha
  split at ha
  · next guard =>
    have hs := guard.2
    simp only [Params.sized, Bool.and_eq_true, beq_iff_eq] at hs
    exact ⟨guard.1, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩
  · contradiction

private theorem last_key (cm : R q) (r : Point q) (v : Fin q)
    (bytes : ByteArray) (y0 : Word) (a : Opening q)
    (he : Wire.encodeOpening p ((plan p tries).oracle H) a = some bytes)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true) :
    (trace H (verify p (plan p tries) y0 cm r v bytes)).getLast?.map
        (fun e => finishView p tries e.1) =
      some (a.proof.wClaim, rows p a.proof.terminal.partials, a.nonce) := by
  have hg : a.nonce < tries ∧ p.sized r a.proof = true := by
    unfold Params.verifyOpening at ha
    dsimp only at ha
    split at ha
    · assumption
    · contradiction
  unfold verify
  rw [(admitted_iff p (plan p tries) r y0 H bytes a).mpr ⟨he, hg⟩]
  change (trace H (body p (plan p tries) cm r v a)).getLast?.map _ = _
  rw [trace_body, keys]
  dsimp only
  rw [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat, Option.map_some]
  change some (a.proof.wClaim, rows p a.proof.terminal.partials, a.nonce % (tries+1)) = _
  rw [Nat.mod_eq_of_lt (by omega)]

variable (cm : R q) (r : Point q) (v : Fin q) (bytes : ByteArray)
  (cm' : R q) (r' : Point q) (v' : Fin q) (bytes' : ByteArray) (y0 : Word)

theorem trace_prefix {a b : Opening q}
    (he : Wire.encodeOpening p ((plan p tries).oracle H) a = some bytes)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true)
    (he' : Wire.encodeOpening p ((plan p tries).oracle H) b = some bytes')
    (hb : p.verifyOpening ((plan p tries).oracle H) cm' r' v' b = true)
    (htrace : trace H (verify p (plan p tries) y0 cm r v bytes) =
      trace H (verify p (plan p tries) y0 cm' r' v' bytes')) :
    cm = cm' ∧ r = r' ∧ v = v' ∧ SamePrefix a b := by
  have ⟨ra, fa, ia, pa⟩ := (sized p tries H ha).2
  have ⟨rb, fb, ib, pb⟩ := (sized p tries H hb).2
  have hlast := last_key p tries H cm r v bytes y0 a he ha
  rw [htrace, last_key p tries H cm' r' v' bytes' y0 b he' hb] at hlast
  obtain ⟨hw, hp, hk⟩ := (Prod.mk.inj (Option.some.inj hlast.symm)).imp_right Prod.mk.inj
  obtain ⟨s,i,m,z,us,vs,log,hu,hv,_,op,_,img,_,_,_,sc,_,_,lu,lv,_,digits,cl,cmv,pt,val,_⟩ :=
    logged p tries H cm r v y0 bytes a he ha
  obtain ⟨s',i',m',z',us',vs',log',hu',hv',_,op',_,img',_,_,_,sc',_,_,lu',lv',_,
    digits',cl',cmv',pt',val',_⟩ := logged p tries H cm' r' v' y0 bytes' b he' hb
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    split_log (log.symm.trans (htrace.trans log')) (lu.trans lu'.symm) (lv.trans lv'.symm)
  refine ⟨cmv.symm.trans cmv', pt.symm.trans pt', val.symm.trans val', hk, op.symm.trans op',
    rows_injective p ia ib (img.symm.trans img'), ?_, sc.symm.trans sc', ?_, hw,
    rows_injective p pa pb hp⟩
  · exact zip_left (hu.symm.trans hu')
      (by rw [← digits, List.length_map, lu, ra])
      (by rw [← digits', List.length_map, lu, rb])
  · exact zip_left (hv.symm.trans hv') (by rw [fa, cl]) (by rw [fb, cl'])

/-- The same terminal statement the verifier checks. Its determinant
depends only on the setup and the replayed position coordinate. -/
def terminalStatement (a : Opening q) : TerminalExtract.Statement q :=
  let t := Params.replay ((plan p tries).oracle H) cm r v a.proof
  ⟨p.setup, a.proof.images, a.proof.terminal.partials, t.1.finalPoint,
    a.proof.wClaim, p.cap⟩

/-- The sign vector for the terminal statement, before reading its response. -/
def finalChallenge (st : TerminalExtract.Statement q) (w : Word) :
    FoldExtract.Challenge st.params :=
  fun i => FoldExtract.Sign.ofFin (signIndex w i.val)

private theorem final_coeff (st : TerminalExtract.Statement q) (w : Word) :
    FoldExtract.coeff st.params (finalChallenge st w) = signs q w st.params.count := by
  funext i
  by_cases hi : i < st.params.count <;>
    simp [FoldExtract.coeff, FoldExtract.extend, finalChallenge, signs, hi]

private def response (a : Opening q) : TerminalExtract.Response q :=
  (a.proof.terminal.z0, a.proof.terminal.z1)

private def withResponse (a : Opening q) (z : TerminalExtract.Response q) : Opening q :=
  ⟨a.nonce, ⟨a.proof.opening, a.proof.images, a.proof.range, a.proof.sClaim,
    a.proof.fused, a.proof.wClaim, ⟨a.proof.terminal.partials, z.1, z.2⟩⟩⟩

omit [NeZero q] in
private theorem SamePrefix.restore {a b : Opening q} (same : SamePrefix a b) :
    withResponse a (response b) = b := by
  rw [withResponse, same.nonce, same.opening, same.images, same.range,
    same.sClaim, same.fused, same.wClaim, same.partials]
  rfl

/-- Both late response elements may vary without changing replay or
the terminal query. The checked shape identifies the challenge length. -/
private theorem final_check (a : Opening q) (z : TerminalExtract.Response q)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v (withResponse a z) = true) :
    let st := terminalStatement p tries H cm r v a
    let w := H (terminalKey (plan p tries) cm r v a H)
    TerminalExtract.check st (finalChallenge st w) z = true := by
  let t := Params.replay ((plan p tries).oracle H) cm r v a.proof
  let w := H (terminalKey (plan p tries) cm r v a H)
  let st := terminalStatement p tries H cm r v a
  have checked : p.verify cm r v {t.1 with terminal := signs q w (2^p.tail)}
      (withResponse a z).proof = true := by
    unfold Params.verifyOpening at ha
    dsimp only at ha
    split at ha
    · exact (Bool.and_eq_true_iff.mp ha).2
    · contradiction
  have count : st.params.count = 2^p.tail := by
    have size : t.1.finalPoint.blocks.length = p.tail :=
      (p.accepted_shape _ _ _ _ _ checked).1.2.2.2.2.2
    exact congrArg (fun n : ℕ => 2^n) size
  change TerminalExtract.check st (finalChallenge st w) z = true
  rw [TerminalExtract.check, final_coeff, count]
  exact (Bool.and_eq_true_iff.mp checked).2

/-- A unit determinant on this one prefix fixes the final response
pair. No assumption about determinants at other prefixes is used. -/
theorem same_opening_of_unit {a b : Opening q} (same : SamePrefix a b)
    (ha : p.verifyOpening ((plan p tries).oracle H) cm r v a = true)
    (hb : p.verifyOpening ((plan p tries).oracle H) cm r v b = true)
    (inv : R q) (hu : inv * TerminalExtract.determinant
      (terminalStatement p tries H cm r v a) = ⟨1,0⟩) : a = b := by
  have left := final_check p tries H cm r v a (response a) ha
  have right := final_check p tries H cm r v a (response b) (by rw [same.restore]; exact hb)
  have hz : response a = response b :=
    TerminalExtract.unique _ inv hu _ _ _ left right
  exact (congrArg (withResponse a) hz).trans same.restore

/-- The unit-free conclusion identifies all public inputs and all data
that precede the final response. The last implication identifies the
full serialized frame when this prefix has a unit determinant. -/
theorem trace_identity
    (ha : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm r v bytes = true)
    (hb : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm' r' v' bytes' = true)
    (htrace : trace H (verify p (plan p tries) y0 cm r v bytes) =
      trace H (verify p (plan p tries) y0 cm' r' v' bytes')) :
    cm = cm' ∧ r = r' ∧ v = v' ∧
      ∃ a b, Wire.decodeOpening p ((plan p tries).oracle H) bytes = some a ∧
        Wire.decodeOpening p ((plan p tries).oracle H) bytes' = some b ∧
        SamePrefix a b ∧
        ∀ inv : R q, inv * TerminalExtract.determinant
          (terminalStatement p tries H cm r v a) = ⟨1,0⟩ →
          a = b ∧ bytes = bytes' := by
  obtain ⟨a, he, hva⟩ := (Wire.verifyOpeningBytes_iff ..).mp ha
  obtain ⟨b, he', hvb⟩ := (Wire.verifyOpeningBytes_iff ..).mp hb
  obtain ⟨rfl, rfl, rfl, same⟩ :=
    trace_prefix p tries H cm r v bytes cm' r' v' bytes' y0 he hva he' hvb htrace
  refine ⟨rfl, rfl, rfl, a, b, Wire.decode_encode_opening _ _ _ _ he,
    Wire.decode_encode_opening _ _ _ _ he', same, ?_⟩
  intro inv hu
  have eq := same_opening_of_unit p tries H cm r v same hva hvb inv hu
  rw [eq] at he
  exact ⟨eq, Option.some.inj (he.symm.trans he')⟩

/-- The determinant hypothesis concerns the first decoded opening only.
Its existence as a canonical decode follows from acceptance. -/
theorem trace_bytes_of_unit
    (ha : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm r v bytes = true)
    (hb : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm' r' v' bytes' = true)
    (htrace : trace H (verify p (plan p tries) y0 cm r v bytes) =
      trace H (verify p (plan p tries) y0 cm' r' v' bytes'))
    (hu : ∀ a, Wire.decodeOpening p ((plan p tries).oracle H) bytes = some a →
      ∃ inv : R q, inv * TerminalExtract.determinant
        (terminalStatement p tries H cm r v a) = ⟨1,0⟩) :
    cm = cm' ∧ r = r' ∧ v = v' ∧ bytes = bytes' := by
  obtain ⟨hc, hr, hv, a, _, hd, _, _, full⟩ :=
    trace_identity p tries H cm r v bytes cm' r' v' bytes' y0 ha hb htrace
  obtain ⟨inv, hi⟩ := hu a hd
  exact ⟨hc, hr, hv, (full inv hi).2⟩

end Cryptix.CertiAkita.OracleReplay.Tagged
