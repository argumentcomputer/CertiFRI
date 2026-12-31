import Cryptix.CertiAkita.TerminalVerifier

/-!
# Augmenting an accepted one-fold reference opening

Replay the original bytes once to determine the terminal point. Every
additional challenge uses the same request and a different slot index.
The caller supplies the terminal witness table. Only the response pair
is appended for each slot, in increasing order. A failed check aborts
the entire packet without a retry or a change of nonce.
-/

namespace Cryptix.CertiAkita.TerminalBatch

variable {q : Nat} [NeZero q] {σ : Type}

/-- Prove the terminal relation for the challenge decoded by `check`. -/
def slotProof (st : TerminalExtract.Statement q) (w : Nat → Fin q) (u : Word) :
    Terminal.Proof q :=
  Terminal.prove w st.r.pos st.r.blocks.length
    (FoldExtract.coeff st.params fun i => sign u i.val)

def slotResponse (st : TerminalExtract.Statement q) (w : Nat → Fin q) (u : Word) :
    TerminalExtract.Response q :=
  let z := slotProof st w u
  (z.z0, z.z1)

/-- Agreement is required with the original disclosures and the carried
scalar. The original response is checked independently on the first replay. -/
def Matches (st : TerminalExtract.Statement q) (w : Nat → Fin q) : Prop :=
  Terminal.images st.setup w st.r.blocks.length = st.images ∧
  Terminal.partials w st.r.pos st.r.blocks.length = st.partials ∧
  mle st.r.coords w = st.v

theorem check_slot_iff (st : TerminalExtract.Statement q) (w : Nat → Fin q)
    (u : Word) (hw : Matches st w) :
    check st u (slotResponse st w u) = true ↔
      Terminal.inBound st.cap (slotProof st w u) = true := by
  obtain ⟨hi, hp, hv⟩ := hw
  unfold check TerminalExtract.check
  rw [← hi, ← hp]
  exact (Terminal.verify_prove_iff st.setup w st.r.pack st.r.pos st.r.blocks st.v
    (FoldExtract.coeff st.params fun i => sign u i.val) st.cap).trans (and_iff_left hv)

/-- Cache each checked pair for serialization. The slot oracle and the
prover are evaluated together, once per index. -/
private def collect? {k : Nat} (st : TerminalExtract.Statement q) (w : Nat → Fin q)
    (draw : Fin k → Word) : Option (Fin k → TerminalExtract.Response q) :=
  let slots := Vector.ofFn fun i : Fin k =>
    let u := draw i
    let z := slotResponse st w u
    (z, check st u z)
  if (List.finRange k).all (fun i => slots[i].2) then some (fun i => slots[i].1)
  else none

private theorem collect_iff {k : Nat} (st : TerminalExtract.Statement q) (w : Nat → Fin q)
    (draw : Fin k → Word) (zs : Fin k → TerminalExtract.Response q) :
    collect? st w draw = some zs ↔
      (∀ i, check st (draw i) (slotResponse st w (draw i)) = true) ∧
      (fun i => slotResponse st w (draw i)) = zs := by
  simp [collect?]

variable (p : Params q) (o : Oracle q σ) (cm : R q) (r : Point q) (v : Fin q)
  (k : Nat) (G : Key p o.tries × Fin k → Word)
  (bytes : ByteArray) (w : Nat → Fin q)

/-- Preserve the entire canonical input as the packet prefix. Reject
unsupported widths and invalid openings before any new challenge. -/
def augment? : Option ByteArray :=
  if 2^p.tail ≤ 256 then do
    let a ← Wire.decodeOpening p o bytes
    let t ← checkedPoint? p o cm r v a
    let x := key p o.tries cm r v a t
    let zs ← collect? (statement p o.tries x) w (fun i : Fin k => G (x,i))
    return bytes ++ TerminalPacket.extraBytes k zs
  else none

/-- Every successful output verifies and contains exactly the supplied
opening. This implication holds for arbitrary witness tables. -/
theorem augment_sound {out : ByteArray}
    (h : augment? p o cm r v k G bytes w = some out) :
    verifyPacket p o cm r v k G out = true ∧
    TerminalPacket.prefix p o.tries out = bytes := by
  unfold augment? at h
  split at h <;> try contradiction
  next width =>
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, finish⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ok, rfl⟩ := (checkedPoint_iff ..).mp ht
    have enc := Wire.encode_decode_opening p o _ _ ha
    have raw : TerminalPacket.encode? p o.tries k (a,zs) = some out :=
      (TerminalPacket.encode_append p o k a zs bytes enc).trans finish
    have decoded := TerminalPacket.decode_encode _ _ _ _ _ raw
    have pref := (TerminalPacket.decode_success p o k out (a,zs) decoded).2.2.1
    refine ⟨(verifyPacket_iff ..).mpr ⟨width, (a,zs), decoded, ok, ?_⟩,
      Option.some.inj (pref.symm.trans enc)⟩
    obtain ⟨valid, rfl⟩ := (collect_iff ..).mp hz
    exact (checkAll_iff ..).mpr valid

private theorem checked_statement (a : Opening q) (t : Point q)
    (ht : checkedPoint? p o cm r v a = some t) :
    statement p o.tries (key p o.tries cm r v a t) = terminal p a t := by
  obtain ⟨ok, rfl⟩ := (checkedPoint_iff ..).mp ht
  unfold Params.verifyOpening at ok
  dsimp only at ok
  split at ok
  · obtain ⟨fit, _, _, hi, hp⟩ := p.accepted_shape _ _ _ _ _ (Bool.and_eq_true_iff.mp ok).2
    exact key_statement p o.tries cm r v a _ hi hp fit.2.2.2.2.2
  · contradiction

/-- On a matching terminal witness, the only remaining condition after
admission is the coefficient cap on every newly generated response. -/
theorem augment_iff (a : Opening q) (t : Point q)
    (width : 2^p.tail ≤ 256)
    (ha : Wire.decodeOpening p o bytes = some a)
    (ht : checkedPoint? p o cm r v a = some t)
    (hw : Matches (terminal p a t) w) :
    (augment? p o cm r v k G bytes w).isSome = true ↔
      ∀ i : Fin k, Terminal.inBound p.cap (slotProof (terminal p a t) w
        (G (key p o.tries cm r v a t, i))) = true := by
  rw [augment?, ite_eq_left width, ha]
  simp only [Option.bind_eq_bind, Option.bind_some, ht, checked_statement p o cm r v a t ht]
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨out, h⟩
    obtain ⟨zs, hz, _⟩ := Option.bind_eq_some_iff.mp h
    have ok := ((collect_iff ..).mp hz).1
    exact fun i => (check_slot_iff _ _ _ hw).mp (ok i)
  · intro bound
    let x := key p o.tries cm r v a t
    let draw := fun i : Fin k => G (x,i)
    let zs := fun i => slotResponse (terminal p a t) w (draw i)
    have ok : collect? (terminal p a t) w draw = some zs :=
      (collect_iff ..).mpr ⟨fun i => (check_slot_iff _ _ _ hw).mpr (bound i), rfl⟩
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨zs, ok, rfl⟩⟩

theorem augment_complete (a : Opening q) (t : Point q)
    (width : 2^p.tail ≤ 256)
    (ha : Wire.decodeOpening p o bytes = some a)
    (ht : checkedPoint? p o cm r v a = some t)
    (hw : Matches (terminal p a t) w)
    (bound : ∀ i : Fin k, Terminal.inBound p.cap (slotProof (terminal p a t) w
      (G (key p o.tries cm r v a t, i))) = true) :
    ∃ out, augment? p o cm r v k G bytes w = some out ∧
      verifyPacket p o cm r v k G out = true ∧
      TerminalPacket.prefix p o.tries out = bytes := by
  have ok := (augment_iff p o cm r v k G bytes w a t width ha ht hw).mpr bound
  obtain ⟨out,hout⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨out, hout, augment_sound p o cm r v k G bytes w hout⟩

end Cryptix.CertiAkita.TerminalBatch
