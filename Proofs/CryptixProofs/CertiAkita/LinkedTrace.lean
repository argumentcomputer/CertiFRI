import CryptixProofs.CertiAkita.OracleReplayDraws

/-!
# Sequential links in a tagged Akita transcript

The first key starts at zero. Every subsequent key contains the linking
half of the immediately preceding answer, including at the two sum-check
boundaries and the transition to the terminal. Ordinals are absolute
positions in the trace. Neither property requires distinct answer words.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ}

/-- The index and incoming link can be read off the preceding log alone. -/
def Linked (p : Params q) (tries : ℕ) (log : List (Key p tries × Word)) : Prop :=
  ∀ pre x w tail, log = pre ++ (x,w) :: tail →
    x.1.val = pre.length ∧ x.2.1 = (pre.getLast?.map (fun e => e.2.1)).getD 0

section Prefix

variable {p : Params q} {tries : ℕ} {log : List (Key p tries × Word)}

theorem Linked.prefix {pre rest : List (Key p tries × Word)}
    (h : Linked p tries (pre ++ rest)) : Linked p tries pre := by
  intro before x w after he
  apply h before x w (after ++ rest)
  rw [he, List.append_assoc, List.cons_append]

/-- Recover a predecessor prefix with the same linkage invariant. -/
theorem Linked.split {x : Key p tries} {w : Word}
    (h : Linked p tries log) (mem : (x,w) ∈ log) :
    ∃ pre tail, log = pre ++ (x,w) :: tail ∧ Linked p tries pre ∧
      x.1.val = pre.length ∧ x.2.1 = (pre.getLast?.map (fun e => e.2.1)).getD 0 := by
  obtain ⟨pre, tail, hl⟩ := List.mem_iff_append.mp mem
  refine ⟨pre, tail, hl, ?_, h pre x w tail hl⟩
  rw [hl] at h
  exact h.prefix

/-- A noninitial entry has an immediate predecessor, with a strictly
smaller ordinal and the exact linking half named by the current key. -/
theorem Linked.predecessor {x : Key p tries} {w : Word}
    (h : Linked p tries log) (mem : (x,w) ∈ log) (hn : 0 < x.1.val) :
    ∃ pre y u tail, log = pre ++ (y,u) :: (x,w) :: tail ∧
      y.1.val + 1 = x.1.val ∧ u.1 = x.2.1 := by
  obtain ⟨front, tail, eq, _, hx, link⟩ := h.split mem
  have ne : front ≠ [] := by rintro rfl; simp [hx] at hn
  obtain ⟨⟨y,u⟩, pre, hr⟩ := List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.mp ne)
  have hf : front = pre.reverse ++ [(y,u)] := by
    rw [← List.reverse_reverse front, hr, List.reverse_cons]
  subst front
  rw [List.getLast?_concat] at link
  have he : log = pre.reverse ++ (y,u) :: (x,w) :: tail := by
    rw [eq, List.append_assoc, List.singleton_append]
  have hy := (h _ _ _ _ he).1
  exact ⟨_, _, _, _, he, by simp [hx, hy], link.symm⟩

/-- The same ordinal cannot identify two different positions in one log. -/
theorem Linked.prefix_unique {pre pre' tail tail' : List (Key p tries × Word)}
    {x y : Key p tries} {w u : Word} (h : Linked p tries log)
    (h₁ : log = pre ++ (x,w) :: tail) (h₂ : log = pre' ++ (y,u) :: tail')
    (hpos : x.1 = y.1) : pre = pre' ∧ x = y ∧ w = u ∧ tail = tail' := by
  have len : pre.length = pre'.length := by
    rw [← (h _ _ _ _ h₁).1, ← (h _ _ _ _ h₂).1, hpos]
  have ⟨hp, ht⟩ := List.append_inj (h₁.symm.trans h₂) len
  simpa only [List.cons.injEq, Prod.mk.injEq, and_assoc] using And.intro hp ht

end Prefix

variable (p : Params q) (tries : ℕ)

private def Segment : Half → List (Key p tries × Word) → Half → Prop
  | incoming, [], outgoing => incoming = outgoing
  | incoming, (x,w) :: rest, outgoing =>
    x.2.1 = incoming ∧ Segment w.1 rest outgoing

private theorem join {a b c : Half} {front back : List (Key p tries × Word)}
    (hf : Segment p tries a front b) (hb : Segment p tries b back c) :
    Segment p tries a (front ++ back) c := by
  induction front generalizing a with
  | nil =>
    rw [Segment] at hf
    exact hf.symm ▸ hb
  | cons e es ih =>
    rw [List.cons_append, Segment]
    rw [Segment] at hf
    exact ⟨hf.1, ih hf.2⟩

private theorem incoming {a b : Half} {pre : List (Key p tries × Word)}
    {x : Key p tries} {w : Word} {tail : List (Key p tries × Word)}
    (h : Segment p tries a (pre ++ (x,w) :: tail) b) :
    x.2.1 = (pre.getLast?.map (fun e => e.2.1)).getD a := by
  induction pre generalizing a with
  | nil =>
    rw [List.nil_append, Segment] at h
    exact h.1
  | cons e es ih =>
    rw [List.cons_append, Segment] at h
    rw [ih h.2]
    cases es with
    | nil => rfl
    | cons f fs =>
      rw [List.getLast?_cons_cons, List.getLast?_eq_getLast_of_ne_nil (by simp)]
      rfl

private theorem linked_of_segment {b : Half} {log : List (Key p tries × Word)}
    (hs : Segment p tries 0 log b)
    (hi : log.map (fun e => e.1.1.val) = List.range (budget p)) :
    Linked p tries log := by
  intro pre x w tail hl
  subst log
  have len : pre.length < budget p := by
    have h := congrArg List.length hi
    simp only [List.length_map, List.length_append, List.length_cons, List.length_range] at h
    omega
  refine ⟨?_, incoming p tries hs⟩
  have h := congrArg (fun xs => xs[pre.length]?) hi
  simp only [List.getElem?_map, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.map_some, List.getElem?_range len, Option.some.injEq] at h
  exact h

variable (H : Key p tries → Word)

private theorem loop {M : Type} (next : RoundDraw p tries M)
    (read : ∀ s m, (next s m).key.2.1 = s.link)
    (write : ∀ s m, ((next s m).answer H).2.link = (H (next s m).key).1)
    (s : State) (msgs : List M) :
    Segment p tries s.link ((roundKeys next H s msgs).map (fun x => (x,H x)))
      (Oracle.replayRounds (fun st m => (next st m).answer H) s msgs).2.link := by
  induction msgs generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [roundKeys, List.map_cons, Segment, Oracle.replayRounds]
    refine ⟨read s m, ?_⟩
    rw [← write]
    exact ih _

variable [NeZero q] (cm : R q) (r : Point q) (v : Fin q)

private theorem all_links (a : Opening q) :
    Segment p tries 0 ((keys (plan p tries) cm r v a H).map (fun x => (x,H x)))
      (H (terminalKey (plan p tries) cm r v a H)).1 := by
  let d := plan p tries
  let π := a.proof
  let start := d.start cm r v π.opening
  let images := d.bindImages (start.answer H).2 π.images
  let st := (images.answer H).2
  let vr := Oracle.replayRounds (d.oracle H).range st π.range
  let mix := d.combine vr.2 π.sClaim
  let last := Oracle.replayRounds (d.oracle H).fused (mix.answer H).2 π.fused
  simp only [keys, List.map_append, List.map_cons, List.map_nil]
  apply join p tries (b := last.2.link)
  · apply join p tries (b := (mix.answer H).2.link)
    · apply join p tries (b := vr.2.link)
      · apply join p tries (b := st.link)
        · exact ⟨rfl, rfl, rfl⟩
        · exact loop p tries H d.range (fun _ _ => rfl) (fun _ _ => rfl) st π.range
      · exact ⟨rfl, rfl⟩
    · exact loop p tries H d.fused (fun _ _ => rfl) (fun _ _ => rfl) (mix.answer H).2 π.fused
  · exact ⟨rfl, rfl⟩

variable (y0 : Word) (bytes : ByteArray)

/-- All links in a byte-accepted trace are the previous recorded answers. -/
theorem linked_accept
    (ha : Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm r v bytes = true) :
    Linked p tries (trace H (verify p (plan p tries) y0 cm r v bytes)) := by
  have hp := trace_positions p tries H cm r v y0 bytes ha
  obtain ⟨a, _, _, hlog⟩ := accepted_trace p (plan p tries) cm r v y0 bytes H ha
  rw [hlog] at hp ⊢
  exact linked_of_segment p tries (all_links p tries H cm r v a) hp

end Cryptix.CertiAkita.OracleReplay.Tagged
