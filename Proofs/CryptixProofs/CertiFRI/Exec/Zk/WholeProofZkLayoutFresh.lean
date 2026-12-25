import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeyOriginFresh
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeyOriginTree

/-!
# Freshness of the layout run

The memoized code on an algebraic part with `MemoShape`, with salt tapes from a table `σ` whose
coordinates carry pairwise distinct salts, is `FQP (GoodW W)` from the empty log, for the set `W`
of the digests that start the initial transcript input or whose four sampled words are all
non-canonical (`fqp_codeK`). Hence the layout run is fresh outside the bad event `BadSO W`, for
every layout, also one that depends on the stream, and `LayoutFresh` holds at the loss of
`avg_ind_badSO_le` (`layoutFresh_memo`).

* The log invariant `LInv`: the answers are pairwise distinct, every transcript payload starts
  with the initial input or with an answer, and the right child of every node key is the answer of
  an earlier entry. A node key whose right child is the last answer is fresh (`LInv.node_fresh`);
  a fresh good answer starts no transcript payload (`unc_new`).
* A salted leaf key carries the salt of its coordinate; a tree visits each coordinate once
  (`Sub`), so its leaf keys are fresh while the coordinates of its tape are unused
  (`fqp_nodeFromTO`).
* A challenger state is anchored (`Anch`), not exhausted, and its output buffer holds the
  remaining words of a good answer (`SInv`); a good answer has a canonical word, so the rejection
  sampling of a base element never runs out (`fqp_sampleBaseWithO`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.DigestWords
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Freshness from good answers: helpers -/

section FQPMore

variable {G : Log ByteAns → Digest → Prop}

theorem FQP.queryThen {α : Type} {x : DomainSep.KeyedInput} {g : Digest → OracleComp ByteAns α}
    {l : Log ByteAns} {P : α → Log ByteAns → Prop} (hx : l.dlookup x = none)
    (hk : ∀ y, G l y → FQP G (g y) (l ++ [⟨x, y⟩]) P) :
    FQP G ((OracleComp.query x).bind g) l P :=
  ⟨hx, hk⟩

/-- A computation without queries keeps the log. -/
theorem fqp_of_queryBound_zero {α : Type} {c : OracleComp ByteAns α} (hc : c.QueryBound 0)
    (l : Log ByteAns) : FQP G c l fun _ l' => l' = l := by
  cases c with
  | pure a => exact FQP.pure rfl
  | queryBind x k => exact absurd hc (queryBound_queryBind_zero x k)

theorem dlookup_snoc_append {l r : Log ByteAns} {x : DomainSep.KeyedInput} {y : Digest}
    (hx : l.dlookup x = none) : (l ++ [(⟨x, y⟩ : Sigma ByteAns)] ++ r).dlookup x = some y := by
  rw [List.append_assoc, List.dlookup_append, hx, Option.none_or, List.singleton_append,
    List.dlookup_cons_eq]

/-- **The result of a fresh run is the run against its final log.** -/
theorem FQP.withRun {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {P : α → Log ByteAns → Prop} (h : FQP G c l P) :
    FQP G c l fun a l' => P a l' ∧ a = c.run (Log.toFun l' fun _ => default) := by
  have key : ∀ (c : OracleComp ByteAns α) (l : Log ByteAns), FQP G c l P →
      FQP G c l fun a l' => P a l' ∧ l <+: l' ∧ c.run (Log.toFun l' fun _ => default) = a := by
    intro c
    induction c with
    | pure a => exact fun l h => ⟨h, List.prefix_refl l, rfl⟩
    | queryBind x k ih =>
      intro l h
      refine ⟨h.1, fun y hy => (ih y _ (h.2 y hy)).mono fun a l' h' => ⟨h'.1, ?_, ?_⟩⟩
      · exact (List.prefix_append _ _).trans h'.2.1
      · obtain ⟨r, rfl⟩ := h'.2.1
        rw [run_queryBind]
        have e : Log.toFun (l ++ [(⟨x, y⟩ : Sigma ByteAns)] ++ r) (fun _ => default) x = y :=
          Log.toFun_of_dlookup _ (dlookup_snoc_append h.1)
        rw [e]
        exact h'.2.2
  exact (key c l h).mono fun a l' h' => ⟨h'.1, h'.2.2.symm⟩

end FQPMore

/-! ## The log invariant -/

section LogInv

variable (sep : DomainSep) (pre : List UInt8)

/-- Every transcript payload of the log starts with `pre` or with an answer of the log. -/
def TChain (l : Log ByteAns) : Prop :=
  ∀ e ∈ l, ∀ P, e.1 = sep.transcriptInput P → Chained pre l P

/-- The right child of every node key of the log is the answer of an earlier entry. -/
def NodeInv (l : Log ByteAns) : Prop :=
  ∀ (l₁ : Log ByteAns) (e : Sigma ByteAns) (l₂ : Log ByteAns), l = l₁ ++ e :: l₂ →
    ∀ a b, e.1 = sep.nodeInput a b → ∃ e' ∈ l₁, (e'.2 : Digest) = b

/-- **The log invariant**: distinct answers, chained transcript payloads, node keys after their
right child. -/
structure LInv (l : Log ByteAns) : Prop where
  nodup : (answers l).Nodup
  chain : TChain sep pre l
  node : NodeInv sep l

/-- The log ends with an entry whose answer is `d`. -/
def LastAns (l : Log ByteAns) (d : Digest) : Prop :=
  ∃ (l₀ : Log ByteAns) (k : DomainSep.KeyedInput), l = l₀ ++ [⟨k, d⟩]

/-- The log `l'` extends `l` by keys that are not transcript keys. -/
def NExt (l l' : Log ByteAns) : Prop :=
  ∃ δ : Log ByteAns, l' = l ++ δ ∧ ∀ e ∈ δ, NonT sep e.1

/-- The log `l'` extends `l` by transcript keys. -/
def TExt (l l' : Log ByteAns) : Prop :=
  ∃ δ : Log ByteAns, l' = l ++ δ ∧ ∀ e ∈ δ, ∃ P, e.1 = sep.transcriptInput P

variable {sep pre}

theorem NExt.refl (l : Log ByteAns) : NExt sep l l :=
  ⟨[], (List.append_nil l).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem NExt.trans {l₁ l₂ l₃ : Log ByteAns} (h₁ : NExt sep l₁ l₂) (h₂ : NExt sep l₂ l₃) :
    NExt sep l₁ l₃ := by
  obtain ⟨δ₁, rfl, h₁⟩ := h₁
  obtain ⟨δ₂, rfl, h₂⟩ := h₂
  refine ⟨δ₁ ++ δ₂, List.append_assoc _ _ _, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem NExt.snoc {l : Log ByteAns} {x : DomainSep.KeyedInput} (y : Digest) (hx : NonT sep x) :
    NExt sep l (l ++ [⟨x, y⟩]) :=
  ⟨[⟨x, y⟩], rfl, fun e he => by rw [List.mem_singleton] at he; subst he; exact hx⟩

theorem NExt.prefix {l l' : Log ByteAns} (h : NExt sep l l') : l <+: l' := by
  obtain ⟨δ, rfl, -⟩ := h
  exact List.prefix_append _ _

theorem TExt.refl (l : Log ByteAns) : TExt sep l l :=
  ⟨[], (List.append_nil l).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem TExt.trans {l₁ l₂ l₃ : Log ByteAns} (h₁ : TExt sep l₁ l₂) (h₂ : TExt sep l₂ l₃) :
    TExt sep l₁ l₃ := by
  obtain ⟨δ₁, rfl, h₁⟩ := h₁
  obtain ⟨δ₂, rfl, h₂⟩ := h₂
  refine ⟨δ₁ ++ δ₂, List.append_assoc _ _ _, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem TExt.snoc {l : Log ByteAns} (P : ByteArray) (y : Digest) :
    TExt sep l (l ++ [⟨sep.transcriptInput P, y⟩]) :=
  ⟨[⟨sep.transcriptInput P, y⟩], rfl,
    fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨P, rfl⟩⟩

theorem TExt.prefix {l l' : Log ByteAns} (h : TExt sep l l') : l <+: l' := by
  obtain ⟨δ, rfl, -⟩ := h
  exact List.prefix_append _ _

theorem Unc.next {A : List UInt8} {l l' : Log ByteAns} (h : Unc sep A l) (hn : NExt sep l l') :
    Unc sep A l' := by
  obtain ⟨δ, rfl, hδ⟩ := hn
  intro e he P hP
  rcases List.mem_append.mp he with he | he
  · exact h e he P hP
  · exact absurd hP (hδ e he P)

theorem Anch.next {s : ChallengerState} {l l' : Log ByteAns} (h : Anch sep s l)
    (hn : NExt sep l l') : Anch sep s l' :=
  let ⟨A, hA, hu⟩ := h
  ⟨A, hA, hu.next hn⟩

theorem nodeInv_nil : NodeInv sep [] := by
  intro l₁ e l₂ h
  cases l₁ <;> simp at h

theorem lInv_nil : LInv sep pre [] :=
  ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, nodeInv_nil⟩

theorem NodeInv.snoc {l : Log ByteAns} (h : NodeInv sep l) {x : DomainSep.KeyedInput} (y : Digest)
    (hx : ∀ a b, x = sep.nodeInput a b → ∃ e' ∈ l, (e'.2 : Digest) = b) :
    NodeInv sep (l ++ [⟨x, y⟩]) := by
  intro l₁ e l₂ he a b hab
  rcases List.append_eq_append_iff.mp he with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil =>
      rw [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [List.append_nil] at h1
      subst h1
      exact hx a b hab
    | cons a₀ a'' =>
      have hlen := congrArg List.length h2
      simp at hlen
  · cases c' with
    | nil =>
      rw [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [List.append_nil] at h1
      subst h1
      exact hx a b hab
    | cons c₀ c'' =>
      rw [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact h l₁ e c'' h1 a b hab

/-- **Appending a good answer** to a query whose payload is chained, if a transcript key, and
whose right child is an answer, if a node key, keeps the invariant. -/
theorem LInv.snoc {W : Finset Digest} {l : Log ByteAns} (h : LInv sep pre l)
    {x : DomainSep.KeyedInput} {y : Digest}
    (ht : ∀ P, x = sep.transcriptInput P → Chained pre l P)
    (hn : ∀ a b, x = sep.nodeInput a b → ∃ e' ∈ l, (e'.2 : Digest) = b)
    (hy : GoodW W l y) : LInv sep pre (l ++ [⟨x, y⟩]) := by
  refine ⟨?_, ?_, h.node.snoc y hn⟩
  · have e : answers (l ++ [⟨x, y⟩]) = answers l ++ [y] := by
      simp [answers]
    rw [e, List.nodup_append]
    refine ⟨h.nodup, List.nodup_singleton y, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb hab
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp ha
    exact hy.1 e' he' rfl
  · intro e he P hP
    rcases List.mem_append.mp he with he | he
    · exact (h.chain e he P hP).mono (List.prefix_append _ _)
    · rw [List.mem_singleton] at he
      subst he
      exact (ht P hP).mono (List.prefix_append _ _)

/-- **A node key whose right child is the last answer is fresh.** -/
theorem LInv.node_fresh {l l₀ : Log ByteAns} {k₀ : DomainSep.KeyedInput} {b : Digest}
    (h : LInv sep pre l) (hl : l = l₀ ++ [⟨k₀, b⟩]) (a : Digest) :
    l.dlookup (sep.nodeInput a b) = none := by
  cases hd : l.dlookup (sep.nodeInput a b) with
  | none => rfl
  | some z =>
    have hm := List.of_mem_dlookup (Option.mem_def.mpr hd)
    obtain ⟨l₁, l₂, hs⟩ := List.append_of_mem hm
    obtain ⟨e', he', hb⟩ := h.node l₁ _ l₂ hs a b rfl
    have hlast : (⟨k₀, b⟩ : Sigma ByteAns) ∈
        ((⟨sep.nodeInput a b, z⟩ : Sigma ByteAns) :: l₂ : Log ByteAns) := by
      rw [hl] at hs
      rcases List.append_eq_append_iff.mp hs with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · cases a' with
        | nil =>
          rw [List.nil_append] at h2
          rw [← h2]
          exact List.mem_singleton_self _
        | cons a₀ a'' =>
          have hlen := congrArg List.length h2
          simp at hlen
      · rw [h2]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    have hnd := h.nodup
    rw [hs, answers, List.map_append] at hnd
    exact (List.disjoint_of_nodup_append hnd (List.mem_map.mpr ⟨e', he', hb⟩)
      (List.mem_map.mpr ⟨_, hlast, rfl⟩)).elim

/-- **A good answer starts no transcript payload** of the log extended by its query, when the
payloads are chained and `pre` is at least as long as a digest, with every digest starting `pre`
in `W`. -/
theorem unc_new {W : Finset Digest} (hpre : ∀ d : Digest, bl d.toBytes <+: pre → d ∈ W)
    (h32 : 32 ≤ pre.length) {l : Log ByteAns} (hc : TChain sep pre l)
    {x : DomainSep.KeyedInput} (hx : ∀ P, x = sep.transcriptInput P → Chained pre l P)
    {y : Digest} (hy : GoodW W l y) : Unc sep (bl y.toBytes) (l ++ [⟨x, y⟩]) := by
  have key : ∀ P, Chained pre l P → ¬ bl y.toBytes <+: bl P := by
    intro P hP hyP
    rcases hP with hP | ⟨e, he, hP⟩
    · exact hy.2 (hpre y (List.prefix_of_prefix_length_le hyP hP
        (by rw [ByteZk.bl_digest_length]; exact h32)))
    · exact hy.1 e he (digest_eq_of_prefix' hP hyP)
  intro e he P hP
  rcases List.mem_append.mp he with he | he
  · exact key P (hc e he P hP)
  · rw [List.mem_singleton] at he
    subst he
    exact key P (hx P hP)

end LogInv

/-! ## Salted leaves and trees -/

section Tree

variable {nF H L : ℕ} (sep : DomainSep) (σ : SaltRnd nF H L)

/-- Some leaf key of the log ends with the salt of the coordinate `c`. -/
def LeafUsed (l : Log ByteAns) (c : Fin (nF + 3) × Fin H × Fin L) : Prop :=
  ∃ e ∈ l, ∃ P, e.1 = sep.leafInput P ∧ (flatSalt σ c).toBytes.data.toList <:+ P.data.toList

/-- The coordinates of the leaves of tape `t` below node `j` of layer `h`, at most `dist` layers
deeper. -/
def Sub (t : Fin (nF + 3)) (h j dist : ℕ) (c : Fin (nF + 3) × Fin H × Fin L) : Prop :=
  c.1 = t ∧ h ≤ c.2.1.val ∧ c.2.1.val ≤ h + dist ∧ c.2.2.val / 2 ^ (c.2.1.val - h) = j

variable (pre : List UInt8)

/-- After a tree from `l`: the invariant, the result is the last answer, no transcript key was
added, and every new leaf coordinate satisfies `S`. -/
def TPost (l : Log ByteAns) (S : Fin (nF + 3) × Fin H × Fin L → Prop) (r : Digest)
    (l' : Log ByteAns) : Prop :=
  LInv sep pre l' ∧ LastAns l' r ∧ NExt sep l l' ∧
    ∀ c, LeafUsed sep σ l' c → LeafUsed sep σ l c ∨ S c

variable {sep σ pre}

theorem fresh_leaf {l : Log ByteAns} {c : Fin (nF + 3) × Fin H × Fin L} {P : ByteArray}
    (hu : ¬ LeafUsed sep σ l c) (hc : (flatSalt σ c).toBytes.data.toList <:+ P.data.toList) :
    l.dlookup (sep.leafInput P) = none := by
  cases hd : l.dlookup (sep.leafInput P) with
  | none => rfl
  | some z => exact absurd ⟨_, List.of_mem_dlookup (Option.mem_def.mpr hd), P, rfl, hc⟩ hu

theorem leafUsed_snoc_leaf (hinj : Function.Injective (flatSalt σ)) {l : Log ByteAns}
    {P : ByteArray} {y : Digest} {c c' : Fin (nF + 3) × Fin H × Fin L}
    (hc : (flatSalt σ c).toBytes.data.toList <:+ P.data.toList)
    (h : LeafUsed sep σ (l ++ [⟨sep.leafInput P, y⟩]) c') : LeafUsed sep σ l c' ∨ c' = c := by
  obtain ⟨e, he, P', hP', hs⟩ := h
  rcases List.mem_append.mp he with he | he
  · exact Or.inl ⟨e, he, P', hP', hs⟩
  · rw [List.mem_singleton] at he
    subst he
    have hPP : P = P' := congrArg DomainSep.KeyedInput.payload hP'
    subst hPP
    exact Or.inr (hinj (salt_eq_of_suffix hs hc))

theorem leafUsed_snoc_of {l : Log ByteAns} {x : DomainSep.KeyedInput} {y : Digest}
    {c : Fin (nF + 3) × Fin H × Fin L} (hx : ∀ P, x ≠ sep.leafInput P)
    (h : LeafUsed sep σ (l ++ [⟨x, y⟩]) c) : LeafUsed sep σ l c := by
  obtain ⟨e, he, P', hP', hs⟩ := h
  rcases List.mem_append.mp he with he | he
  · exact ⟨e, he, P', hP', hs⟩
  · rw [List.mem_singleton] at he
    subst he
    exact absurd hP' (hx P')

theorem leafUsed_of_text {l l' : Log ByteAns} (hn : TExt sep l l')
    {c : Fin (nF + 3) × Fin H × Fin L} (h : LeafUsed sep σ l' c) : LeafUsed sep σ l c := by
  obtain ⟨δ, rfl, hδ⟩ := hn
  obtain ⟨e, he, P', hP', hs⟩ := h
  rcases List.mem_append.mp he with he | he
  · exact ⟨e, he, P', hP', hs⟩
  · obtain ⟨P, hP⟩ := hδ e he
    exact absurd (hP'.symm.trans hP) (sep.leafInput_ne_transcriptInput P' P)

theorem sub_child {t : Fin (nF + 3)} {h j dist : ℕ} {c : Fin (nF + 3) × Fin H × Fin L} (b : ℕ)
    (hb : b < 2) (hc : Sub t (h + 1) (2 * j + b) dist c) : Sub t h j (dist + 1) c := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨h1, by omega, by omega, ?_⟩
  have e : c.2.1.val - h = (c.2.1.val - (h + 1)) + 1 := by omega
  rw [e, pow_succ, ← Nat.div_div_eq_div_mul, h4]
  omega

theorem sub_disj {t : Fin (nF + 3)} {h j dist : ℕ} {c : Fin (nF + 3) × Fin H × Fin L}
    (h₁ : Sub t (h + 1) (2 * j) dist c) (h₂ : Sub t (h + 1) (2 * j + 1) dist c) : False := by
  have e := h₁.2.2.2.symm.trans h₂.2.2.2
  omega

theorem sub_self {t : Fin (nF + 3)} {h j dist : ℕ} {c : Fin (nF + 3) × Fin H × Fin L}
    (h1 : c.1 = t) (h2 : c.2.1.val = h) (h3 : c.2.2.val = j) : Sub t h j dist c := by
  refine ⟨h1, by omega, by omega, ?_⟩
  rw [h2, h3, Nat.sub_self, pow_zero, Nat.div_one]

theorem leafNonT (P : ByteArray) : NonT sep (sep.leafInput P) :=
  fun input => sep.leafInput_ne_transcriptInput P input

theorem nodeNonT (a b : Digest) : NonT sep (sep.nodeInput a b) :=
  fun input => sep.nodeInput_ne_transcriptInput a b input

theorem leaf_snoc {W : Finset Digest} {l : Log ByteAns} (hl : LInv sep pre l) {P : ByteArray}
    {y : Digest} (hy : GoodW W l y) : LInv sep pre (l ++ [⟨sep.leafInput P, y⟩]) :=
  hl.snoc (fun P' h => absurd h (sep.leafInput_ne_transcriptInput P P'))
    (fun a b h => absurd h (sep.leafInput_ne_nodeInput P a b)) hy

theorem node_snoc {W : Finset Digest} {l : Log ByteAns} (hl : LInv sep pre l) {a b : Digest}
    (hb : LastAns l b) {y : Digest} (hy : GoodW W l y) :
    LInv sep pre (l ++ [⟨sep.nodeInput a b, y⟩]) := by
  refine hl.snoc (fun P' h => absurd h (sep.nodeInput_ne_transcriptInput a b P'))
    (fun a' b' h => ?_) hy
  obtain ⟨l₀, k₀, rfl⟩ := hb
  rw [← (DomainSep.nodeInput_injective sep h).2]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

variable {W : Finset Digest}

theorem fqp_injectAtO {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))
    (hinj : Function.Injective (flatSalt σ)) (t : Fin (nF + 3)) {h j : ℕ}
    (hleaf : (ms.any fun M => M.logHeight = h) = true → ∃ (hh : h < H) (hj : j < L),
      (flatSalt σ (t, ⟨h, hh⟩, ⟨j, hj⟩)).toBytes.data.toList <:+
        (enc (Merkle.Tree.groupAt ms h j).toArray).data.toList)
    {l : Log ByteAns} {c : Digest} (hl : LInv sep pre l) (hc : LastAns l c)
    (hu : ∀ c' : Fin (nF + 3) × Fin H × Fin L, c'.1 = t → c'.2.1.val = h → c'.2.2.val = j →
      ¬ LeafUsed sep σ l c') :
    FQP (GoodW W) (injectAtO sep enc ms h j c) l fun r l' =>
      TPost sep σ pre l (fun c' => c'.1 = t ∧ c'.2.1.val = h ∧ c'.2.2.val = j) r l' := by
  unfold injectAtO
  split_ifs with hany
  · obtain ⟨hh, hj, hs⟩ := hleaf hany
    refine FQP.queryThen (fresh_leaf (hu _ rfl rfl rfl) hs) fun r hr => ?_
    have hl₁ : LInv sep pre
        (l ++ [⟨sep.leafInput (enc (Merkle.Tree.groupAt ms h j).toArray), r⟩]) :=
      leaf_snoc hl hr
    refine ⟨hl₁.node_fresh rfl c, fun y hy => FQP.pure ⟨node_snoc hl₁ ⟨_, _, rfl⟩ hy,
      ⟨_, _, rfl⟩, (NExt.snoc r (leafNonT _)).trans (NExt.snoc y (nodeNonT _ _)),
      fun c' hc' => ?_⟩⟩
    rcases leafUsed_snoc_leaf hinj hs
      (leafUsed_snoc_of (fun P h => sep.leafInput_ne_nodeInput P c r h.symm) hc') with h' | rfl
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact FQP.pure ⟨hl, hc, NExt.refl l, fun c' h => Or.inl h⟩

/-- **The keys of a tree that keeps its nodes are fresh** while the coordinates below its root
are unused: each leaf carries the salt of its own coordinate, each node key the last answer as
right child. -/
theorem fqp_nodeFromTO {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))
    (hinj : Function.Injective (flatSalt σ)) (t : Fin (nF + 3)) (top : ℕ)
    (hleaf : ∀ h j, h ≤ top → j < 2 ^ h → (ms.any fun M => M.logHeight = h) = true →
      ∃ (hh : h < H) (hj : j < L), (flatSalt σ (t, ⟨h, hh⟩, ⟨j, hj⟩)).toBytes.data.toList <:+
        (enc (Merkle.Tree.groupAt ms h j).toArray).data.toList)
    (htop : (ms.any fun M => M.logHeight = top) = true) :
    ∀ dist h j (l : Log ByteAns), h + dist = top → j < 2 ^ h → LInv sep pre l →
      (∀ c, Sub t h j dist c → ¬ LeafUsed sep σ l c) →
      FQP (GoodW W) (nodeFromTO sep enc ms dist h j) l fun r l' =>
        TPost sep σ pre l (Sub t h j dist) r.1 l'
  | 0, h, j, l, hh, hj, hl, hu => by
    have e : h = top := by omega
    subst e
    obtain ⟨h1, h2, hs⟩ := hleaf h j le_rfl hj htop
    refine FQP.queryThen (fresh_leaf (hu _ (sub_self rfl rfl rfl)) hs) fun r hr =>
      FQP.pure ⟨leaf_snoc hl hr, ⟨_, _, rfl⟩, NExt.snoc r (leafNonT _), fun c' hc' => ?_⟩
    rcases leafUsed_snoc_leaf hinj hs hc' with h' | rfl
    · exact Or.inl h'
    · exact Or.inr (sub_self rfl rfl rfl)
  | dist + 1, h, j, l, hh, hj, hl, hu => by
    have hp : 2 ^ (h + 1) = 2 ^ h * 2 := pow_succ 2 h
    refine (fqp_nodeFromTO enc ms hinj t top hleaf htop dist (h + 1) (2 * j) l (by omega)
      (by omega) hl fun c hc => hu c (sub_child 0 (by omega) hc)).bind fun a l₁ ha => ?_
    obtain ⟨hl₁, -, hn₁, hu₁⟩ := ha
    refine (fqp_nodeFromTO enc ms hinj t top hleaf htop dist (h + 1) (2 * j + 1) l₁ (by omega)
      (by omega) hl₁ fun c hc hcu => ?_).bind fun b l₂ hb => ?_
    · rcases hu₁ c hcu with h' | h'
      · exact hu c (sub_child 1 (by omega) hc) h'
      · exact sub_disj h' hc
    obtain ⟨hl₂, hlast₂, hn₂, hu₂⟩ := hb
    obtain ⟨l₀, k₀, hk₀⟩ := hlast₂
    refine FQP.queryThen (hl₂.node_fresh hk₀ a.1) fun c hc => ?_
    have hl₃ : LInv sep pre (l₂ ++ [⟨sep.nodeInput a.1 b.1, c⟩]) :=
      node_snoc hl₂ ⟨l₀, k₀, hk₀⟩ hc
    have hu₃ : ∀ c', LeafUsed sep σ (l₂ ++ [⟨sep.nodeInput a.1 b.1, c⟩]) c' →
        LeafUsed sep σ l c' ∨ Sub t (h + 1) (2 * j) dist c' ∨
          Sub t (h + 1) (2 * j + 1) dist c' := by
      intro c' hc'
      rcases hu₂ c' (leafUsed_snoc_of (fun P h => sep.leafInput_ne_nodeInput P _ _ h.symm) hc')
        with h' | h'
      · rcases hu₁ c' h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h')
    refine (fqp_injectAtO enc ms hinj t (fun hany => hleaf h j (by omega) hj hany) hl₃
      ⟨_, _, rfl⟩ fun c' h1 h2 h3 hcu => ?_).bind fun d l₄ hd => FQP.pure ?_
    · rcases hu₃ c' hcu with h' | h' | h'
      · exact hu c' (sub_self h1 h2 h3) h'
      · have := h'.2.1
        omega
      · have := h'.2.1
        omega
    · obtain ⟨hl₄, hlast₄, hn₄, hu₄⟩ := hd
      refine ⟨hl₄, hlast₄, hn₁.trans (hn₂.trans ((NExt.snoc c (nodeNonT _ _)).trans hn₄)),
        fun c' hc' => ?_⟩
      rcases hu₄ c' hc' with h' | ⟨h1, h2, h3⟩
      · rcases hu₃ c' h' with h'' | h'' | h''
        · exact Or.inl h''
        · exact Or.inr (sub_child 0 (by omega) h'')
        · exact Or.inr (sub_child 1 (by omega) h'')
      · exact Or.inr (sub_self h1 h2 h3)

/-- **A salted leaf of a tree that fits the table ends with the salt of its coordinate.** -/
theorem saltAt_leaf {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    {ms : List (Matrix T)} (hfit : DimsFit H L (saltGroups (dimsOf ms).toList))
    (σ : SaltRnd nF H L) (t : Fin (nF + 3)) {h j : ℕ}
    (hle : h ≤ Merkle.maxLogHeight (dimsOf ms).toList) (hj : j < 2 ^ h)
    (hany : (ms.any fun M => M.logHeight = h) = true) :
    ∃ (hh : h < H) (hj' : j < L), (flatSalt σ (t, ⟨h, hh⟩, ⟨j, hj'⟩)).toBytes.data.toList <:+
      (enc (Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j).toArray).data.toList := by
  have hmem : h ∈ saltGroups (dimsOf ms).toList :=
    Cryptix.CertiFRI.Oracle.mem_saltGroups.mpr ⟨hle, by rw [Merkle.hasHeight_dimsOf]; exact hany⟩
  obtain ⟨h1, h2⟩ := hfit h hmem
  have hj' : j < L := by omega
  have hg : Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j =
      (Merkle.Tree.groupAt ms h j).map Sum.inl ++ [Sum.inr (tapeOf (σ t) h j)] :=
    groupAt_saltedMs ms (tapeOf (σ t)) hany hle j
  refine ⟨h1, hj', ?_⟩
  show (σ t ⟨h, h1⟩ ⟨j, hj'⟩).toBytes.data.toList <:+ _
  rw [hg, hsnoc, tapeOf_eq (σ t) h1 hj', ByteArray.data_append, Array.toList_append]
  exact List.suffix_append _ _

/-- **A salted commitment on tape `t`** has fresh keys while only coordinates of earlier tapes
are used; afterwards only coordinates of tapes up to `t` are used. -/
theorem fqp_saltedCommitTO {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    {ms : List (Matrix T)} (hne : ms ≠ []) (hfit : DimsFit H L (saltGroups (dimsOf ms).toList))
    (hinj : Function.Injective (flatSalt σ)) (t : Fin (nF + 3)) {l : Log ByteAns}
    (hl : LInv sep pre l) (hb : ∀ c, LeafUsed sep σ l c → c.1.val < t.val) :
    FQP (GoodW W) (saltedCommitTO sep enc ms (tapeOf (σ t))) l fun _ l' =>
      LInv sep pre l' ∧ NExt sep l l' ∧ ∀ c, LeafUsed sep σ l' c → c.1.val < t.val + 1 := by
  unfold saltedCommitTO
  refine (fqp_nodeFromTO enc (saltedMats ms (tapeOf (σ t))) hinj t _ ?_
    (any_maxLogHeight (saltedMats_ne_nil hne _)) _ 0 0 l (by omega) (by simp) hl
    fun c hc hcu => ?_).mono fun r l' h => ⟨h.1, h.2.2.1, fun c hc => ?_⟩
  · intro h j hle hj hany
    rw [maxLogHeight_saltedMats] at hle
    have hany' : (ms.any fun M => M.logHeight = h) = true :=
      (any_saltedMs ms (tapeOf (σ t)) h).symm.trans hany
    exact saltAt_leaf enc hsnoc hfit σ t hle hj hany'
  · have := hb c hcu
    rw [hc.1] at this
    omega
  · rcases h.2.2.2 c hc with h' | h'
    · have := hb c h'
      omega
    · rw [h'.1]
      omega

end Tree

/-! ## The challenger -/

section Challenger

/-- All four sampled words of `d` are non-canonical. -/
def NC (d : Digest) : Prop := ∀ j : Fin 4, Goldilocks.ofCanonical? (readWords d j) = none

/-- The conditions on the excluded set `W`: it holds every digest with four non-canonical words
and every digest that starts `pre`, which is at least as long as a digest. -/
structure WOk (W : Finset Digest) (pre : List UInt8) : Prop where
  nc : ∀ d, NC d → d ∈ W
  start : ∀ d : Digest, bl d.toBytes <+: pre → d ∈ W
  len : 32 ≤ pre.length

variable (sep : DomainSep) (pre : List UInt8)

/-- **The state invariant**: not exhausted, the input chained and anchored, and the output buffer
empty or holding the remaining words of a digest that has a canonical word. -/
structure SInv (l : Log ByteAns) (s : ChallengerState) : Prop where
  ex : s.exhausted = false
  chain : Chained pre l s.input
  anch : Anch sep s l
  al : s.output = [] ∨ ∃ (d : Digest) (k : Fin 4), 1 ≤ k.val ∧ s = wordsState d k.val ∧ ¬ NC d

/-- Enough words remain for rejection sampling with `n` attempts to reach a canonical word. -/
def Ok (n : ℕ) (s : ChallengerState) : Prop :=
  (s.output = [] ∧ 4 ≤ n) ∨ ∃ (d : Digest) (k : Fin 4), 1 ≤ k.val ∧ s = wordsState d k.val ∧
    ¬ NC d ∧ (8 ≤ n + k.val ∨
      ((∀ j : Fin 4, j.val < k.val → Goldilocks.ofCanonical? (readWords d j) = none) ∧
        4 ≤ n + k.val))

variable {sep pre} {W : Finset Digest}

theorem SInv.next {l l' : Log ByteAns} {s : ChallengerState} (h : SInv sep pre l s)
    (hn : NExt sep l l') : SInv sep pre l' s :=
  ⟨h.ex, h.chain.mono hn.prefix, h.anch.next hn, h.al⟩

theorem SInv.observe3 {l : Log ByteAns} {s : ChallengerState} (h : SInv sep pre l s)
    (o : Observation Goldilocks GoldilocksExt3 Digest) : SInv sep pre l (s.observe3 o) :=
  ⟨(observe3_exhausted s o).trans h.ex, h.chain.extend (bl_observe3 s o), h.anch.observe3 o,
    Or.inl (observe3_output s o)⟩

theorem SInv.obs3 {l : Log ByteAns} :
    ∀ (os : List (Observation Goldilocks Ext Digest)) {s : ChallengerState},
      SInv sep pre l s → SInv sep pre l (obs3 s os)
  | [], _, h => h
  | o :: os, _, h => SInv.obs3 os (h.observe3 o)

theorem len_of_chained {l : Log ByteAns} {b : ByteArray} (hw : WOk W pre)
    (h : Chained pre l b) : 32 ≤ (bl b).length := by
  rcases h with h | ⟨e, -, h⟩
  · exact hw.len.trans h.length_le
  · rw [← ByteZk.bl_digest_length e.2]
    exact h.length_le

theorem wordsState_output_ne {d : Digest} {k : Fin 4} :
    (wordsState d k.val).output.length = 32 - 8 * k.val := by
  have := sampleOrder_length d
  rw [sampleOrder] at this
  simp only [wordsState, List.length_drop, this]

theorem lInv_tsnoc {l : Log ByteAns} (hl : LInv sep pre l) {P : ByteArray}
    (hP : Chained pre l P) {y : Digest} (hy : GoodW W l y) :
    LInv sep pre (l ++ [⟨sep.transcriptInput P, y⟩]) := by
  refine hl.snoc (fun P' h => ?_) (fun a b h => absurd h.symm
    (sep.nodeInput_ne_transcriptInput a b P)) hy
  have e : P = P' := congrArg DomainSep.KeyedInput.payload h
  exact e ▸ hP

theorem chained_tsnoc {l : Log ByteAns} {P : ByteArray} (hP : Chained pre l P) :
    ∀ P', sep.transcriptInput P = sep.transcriptInput P' → Chained pre l P' := fun P' h => by
  have e : P = P' := congrArg DomainSep.KeyedInput.payload h
  exact e ▸ hP

/-- **The state after a fresh transcript query** with a good answer `y`. -/
theorem sInv_fresh_word (hw : WOk W pre) {l : Log ByteAns} (hl : LInv sep pre l) {P : ByteArray}
    (hP : Chained pre l P) {y : Digest} (hy : GoodW W l y) :
    SInv sep pre (l ++ [⟨sep.transcriptInput P, y⟩]) (wordsState y 1) :=
  ⟨rfl, .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.prefix_refl _⟩,
    ⟨bl y.toBytes, List.prefix_refl _, unc_new hw.start hw.len hl.chain (chained_tsnoc hP) hy⟩,
    Or.inr ⟨y, 1, le_rfl, rfl, fun hnc => hy.2 (hw.nc y hnc)⟩⟩

theorem sInv_wordsState_succ {l : Log ByteAns} {d : Digest} {k : Fin 4} (hk : 1 ≤ k.val)
    (hs : SInv sep pre l (wordsState d k.val)) (hd : ¬ NC d) :
    SInv sep pre l (wordsState d (k.val + 1)) := by
  refine ⟨rfl, hs.chain, hs.anch, ?_⟩
  by_cases h3 : k.val = 3
  · left
    rw [h3]
    exact wordsState_four_output d
  · right
    exact ⟨d, ⟨k.val + 1, by omega⟩, by simp, rfl, hd⟩

/-- A word from a state that hashes next: a fresh query, whose good answer gives the word. -/
theorem fqp_sampleBytes8_nil (hw : WOk W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInv sep pre l s) (hout : s.output = []) :
    FQP (GoodW W) (sampleBytesO sep 8 0 0 s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2 ∧ ∃ d, ¬ NC d ∧ p = (readWords d 0, wordsState d 1) := by
  rw [sampleBytesO_eight_of_nil sep hout]
  exact ⟨hs.anch.fresh, fun y hy => FQP.pure ⟨lInv_tsnoc hl hs.chain hy, TExt.snoc _ _,
    sInv_fresh_word hw hl hs.chain hy, y, fun hnc => hy.2 (hw.nc y hnc), rfl⟩⟩

theorem fqp_sampleBytes8 (hw : WOk W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInv sep pre l s) :
    FQP (GoodW W) (sampleBytesO sep 8 0 0 s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2 := by
  rcases hs.al with hout | ⟨d, k, hk, rfl, hd⟩
  · exact (fqp_sampleBytes8_nil hw hl hs hout).mono fun p l' h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [sampleBytesO_eight_wordsState sep d k hk]
    exact FQP.pure ⟨hl, TExt.refl l, sInv_wordsState_succ hk hs hd⟩

/-- **Rejection sampling of a base element succeeds** within its budget: every good answer has
a canonical word. -/
theorem fqp_sampleBaseWithO (hw : WOk W pre) : ∀ (n : ℕ) (s : ChallengerState) (l : Log ByteAns),
    LInv sep pre l → SInv sep pre l s → Ok n s →
    FQP (GoodW W) (sampleBaseWithO sep n s) l fun r l' => LInv sep pre l' ∧ TExt sep l l' ∧
      ∃ a s', r = some (a, s') ∧ SInv sep pre l' s'
  | 0, s, l, _, _, hok => by
    exfalso
    rcases hok with ⟨-, h⟩ | ⟨d, k, hk, -, -, h | ⟨-, h⟩⟩
    · omega
    · have := k.isLt
      omega
    · have := k.isLt
      omega
  | n + 1, s, l, hl, hs, hok => by
    have e : sampleBaseWithO sep (n + 1) s = (sampleBytesO sep 8 0 0 s).bind fun p =>
        match Goldilocks.ofCanonical? p.1 with
        | some a => .pure (some (a, p.2))
        | none => sampleBaseWithO sep n p.2 := by
      simp only [sampleBaseWithO, hs.ex, Bool.false_eq_true, ↓reduceIte]
      try rfl
    rw [e]
    rcases hok with ⟨hout, hn⟩ | ⟨d, k, hk, rfl, hd, hb⟩
    · refine (fqp_sampleBytes8_nil hw hl hs hout).bind fun p l₁ hp => ?_
      obtain ⟨hl₁, ht₁, hs₁, d, hd, rfl⟩ := hp
      cases hc : Goldilocks.ofCanonical? (readWords d 0) with
      | some a =>
        exact FQP.pure ⟨hl₁, ht₁, a, _, rfl, hs₁⟩
      | none =>
        refine (fqp_sampleBaseWithO hw n _ l₁ hl₁ hs₁ (Or.inr ⟨d, 1, le_rfl, rfl, hd,
          Or.inr ⟨fun j hj => ?_, by omega⟩⟩)).mono fun r l' h => ⟨h.1, ht₁.trans h.2.1, h.2.2⟩
        have hj0 : j = 0 := Fin.ext (by simp at hj; omega)
        subst hj0
        exact hc
    · rw [sampleBytesO_eight_wordsState sep d k hk, OracleComp.pure_bind]
      have hs' := sInv_wordsState_succ hk hs hd
      cases hc : Goldilocks.ofCanonical? (readWords d k) with
      | some a =>
        exact FQP.pure ⟨hl, TExt.refl l, a, _, rfl, hs'⟩
      | none =>
        refine fqp_sampleBaseWithO hw n _ l hl hs' ?_
        by_cases h3 : k.val = 3
        · left
          refine ⟨by rw [h3]; exact wordsState_four_output d, ?_⟩
          rcases hb with hb | ⟨hb, -⟩
          · omega
          · exfalso
            refine hd fun j => ?_
            by_cases hj : j.val < k.val
            · exact hb j hj
            · have : j = k := Fin.ext (by have := j.isLt; omega)
              subst this
              exact hc
        · right
          refine ⟨d, ⟨k.val + 1, by omega⟩, by simp, rfl, hd, ?_⟩
          rcases hb with hb | ⟨hb, hb'⟩
          · exact Or.inl (by simp only; omega)
          · refine Or.inr ⟨fun j hj => ?_, by simp only; omega⟩
            by_cases hj' : j.val < k.val
            · exact hb j hj'
            · have : j = k := Fin.ext (by simp only at hj; omega)
              subst this
              exact hc

theorem ok_of_sInv {l : Log ByteAns} {s : ChallengerState} (hs : SInv sep pre l s) {n : ℕ}
    (hn : 8 ≤ n) : Ok n s := by
  rcases hs.al with h | ⟨d, k, hk, rfl, hd⟩
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨d, k, hk, rfl, hd, Or.inl (by omega)⟩

theorem fqp_sampleExt3O (hw : WOk W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInv sep pre l s) :
    FQP (GoodW W) (sampleExt3O sep s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2 := by
  have h8 : 8 ≤ ChallengerState.rejectionFuel := by decide
  unfold sampleExt3O
  refine (fqp_sampleBaseWithO hw _ s l hl hs (ok_of_sInv hs h8)).bind fun r₀ l₀ h₀ => ?_
  obtain ⟨hl₀, ht₀, c0, s₁, rfl, hs₁⟩ := h₀
  refine (fqp_sampleBaseWithO hw _ s₁ l₀ hl₀ hs₁ (ok_of_sInv hs₁ h8)).bind fun r₁ l₁ h₁ => ?_
  obtain ⟨hl₁, ht₁, c1, s₂, rfl, hs₂⟩ := h₁
  refine (fqp_sampleBaseWithO hw _ s₂ l₁ hl₁ hs₂ (ok_of_sInv hs₂ h8)).bind fun r₂ l₂ h₂ => ?_
  obtain ⟨hl₂, ht₂, c2, s₃, rfl, hs₃⟩ := h₂
  exact FQP.pure ⟨hl₂, ht₀.trans (ht₁.trans ht₂), hs₃⟩

theorem fqp_sampleExtManyO (hw : WOk W pre) : ∀ (k : ℕ) (s : ChallengerState) (l : Log ByteAns),
    LInv sep pre l → SInv sep pre l s →
    FQP (GoodW W) (sampleExtManyO sep k s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2
  | 0, _, l, hl, hs => FQP.pure ⟨hl, TExt.refl l, hs⟩
  | k + 1, _, _, hl, hs => (fqp_sampleExt3O hw hl hs).bind fun p l₁ hp =>
      (fqp_sampleExtManyO hw k p.2 l₁ hp.1 hp.2.2).bind fun _ _ hq =>
        FQP.pure ⟨hq.1, hp.2.1.trans hq.2.1, hq.2.2⟩

theorem fqp_scheduleO (hw : WOk W pre) {s : ChallengerState} {l : Log ByteAns} (mw mo : ℕ)
    (hl : LInv sep pre l) (hs : SInv sep pre l s) :
    FQP (GoodW W) (scheduleO sep s mw mo) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2 :=
  (fqp_sampleExtManyO hw _ s l hl hs).bind fun p l₁ hp =>
    (fqp_sampleExtManyO hw _ p.2 l₁ hp.1 hp.2.2).bind fun _ _ hq =>
      FQP.pure ⟨hq.1, hp.2.1.trans hq.2.1, hq.2.2⟩

theorem fqp_lookupChallengesO (hw : WOk W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInv sep pre l s) :
    FQP (GoodW W) (lookupChallengesO sep s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2.2 :=
  (fqp_sampleExt3O hw hl hs).bind fun _ _ hp =>
    (fqp_sampleExt3O hw hp.1 (hp.2.2.observe3 _)).bind fun _ _ hq =>
      FQP.pure ⟨hq.1, hp.2.1.trans hq.2.1, hq.2.2.observe3 (.ext _)⟩

theorem fqp_sampleBitsO (hw : WOk W pre) (bits : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInv sep pre l s) :
    FQP (GoodW W) (sampleBitsO sep s bits) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' p.2 :=
  (fqp_sampleBytes8 hw hl hs).bind fun _ _ hp => FQP.pure hp

theorem fqp_sampleIndicesO (hw : WOk W pre) (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState) (l : Log ByteAns), LInv sep pre l → SInv sep pre l s →
      FQP (GoodW W) (sampleIndicesO sep bits count s) l fun _ l' =>
        LInv sep pre l' ∧ TExt sep l l'
  | 0, _, l, hl, _ => FQP.pure ⟨hl, TExt.refl l⟩
  | count + 1, _, _, hl, hs => (fqp_sampleBitsO hw bits hl hs).bind fun p l₁ hp =>
      (fqp_sampleIndicesO hw bits count p.2 l₁ hp.1 hp.2.2).bind fun _ _ hq =>
        FQP.pure ⟨hq.1, hp.2.1.trans hq.2⟩

variable (sep pre) in
/-- The kept state of a failed search: anchored as in `FirstInv`, and the rest of the state
invariant. -/
def FirstOk (s : ChallengerState) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns) :
    Prop :=
  FirstInv sep s first l ∧ ∀ q, first = some q → q.2.exhausted = false ∧
    Chained pre l q.2.input ∧ (q.2.output = [] ∨
      ∃ (d : Digest) (k : Fin 4), 1 ≤ k.val ∧ q.2 = wordsState d k.val ∧ ¬ NC d)

/-- **The memoized search has fresh queries** and ends in the state invariant, for distinct
candidate encodings. -/
theorem fqp_grindCheckMO (hw : WOk W pre) {bits : ℕ} {s : ChallengerState} {A : List UInt8}
    (hA : A <+: bl s.input) {F : ℕ}
    (hdist : ∀ v v', v ≤ F → v' ≤ F → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns), w + fuel ≤ F →
      (first = none → w = 0) → LInv sep pre l → Chained pre l s.input →
      GrindInv sep s A w l → FirstOk sep pre s first l →
      FQP (GoodW W) (grindCheckMO sep bits fuel w first s) l fun r l' =>
        LInv sep pre l' ∧ TExt sep l l' ∧ SInv sep pre l' r.2.2
  | 0, w, none, l, hwF, h0, hl, hch, hg, _ => by
    obtain rfl := h0 rfl
    show FQP _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).bind fun p =>
      .pure (Goldilocks.ofNat 0, !p.2.exhausted && (p.1 == 0), p.2)) l _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind]
    have hP : Chained pre l (s.observe3 (.base (Goldilocks.ofNat 0))).input :=
      hch.extend (bl_observe3 _ _)
    refine ⟨cand_fresh hg hA (by omega) hdist, fun d hd => ?_⟩
    simp only [OracleComp.pure_bind]
    exact FQP.pure ⟨lInv_tsnoc hl hP hd, TExt.snoc _ _, sInv_fresh_word hw hl hP hd⟩
  | 0, _, some q, l, _, _, hl, _, _, hf => by
    obtain ⟨A', h1, h2, -, -⟩ := hf.1 q rfl
    obtain ⟨hex, hch, hal⟩ := hf.2 q rfl
    exact FQP.pure ⟨hl, TExt.refl l, hex, hch, ⟨A', h1, h2⟩, hal⟩
  | fuel + 1, w, first, l, hwF, h0, hl, hch, hg, hf => by
    show FQP _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
      else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s) l _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind]
    have hP : Chained pre l (s.observe3 (.base (Goldilocks.ofNat w))).input :=
      hch.extend (bl_observe3 _ _)
    have h32 := len_of_chained hw hch
    refine ⟨cand_fresh hg hA (by omega) hdist, fun d hd => ?_⟩
    have hu := unc_new hw.start hw.len hl.chain (chained_tsnoc hP) hd
    have hl' := lInv_tsnoc hl hP hd
    simp only [OracleComp.pure_bind]
    split_ifs with hp
    · exact FQP.pure ⟨hl', TExt.snoc _ _, sInv_fresh_word hw hl hP hd⟩
    · have hKw : ∀ e ∈ l ++ [(⟨sep.transcriptInput
            (s.observe3 (.base (Goldilocks.ofNat w))).input, d⟩ : Sigma ByteAns)], e ∉ l →
            ∀ P, e.1 = sep.transcriptInput P →
              P = (s.observe3 (.base (Goldilocks.ofNat w))).input := by
        intro e he hnl P hP'
        rcases List.mem_append.mp he with he | he
        · exact absurd he hnl
        · rw [List.mem_singleton] at he
          subst he
          exact (congrArg DomainSep.KeyedInput.payload hP').symm
      refine (fqp_grindCheckMO hw hA hdist fuel (w + 1) _ _ (by omega)
        (fun h => by cases first <;> cases h) hl' (hch.mono (List.prefix_append _ _)) ?_
        ⟨?_, ?_⟩).mono fun r l' h => ⟨h.1, (TExt.snoc _ _).trans h.2.1, h.2.2⟩
      · intro e he P hP' hAP
        by_cases hnl : e ∈ l
        · obtain ⟨v, hv, hPv⟩ := hg e hnl P hP' hAP
          exact ⟨v, by omega, hPv⟩
        · exact ⟨w, by omega, hKw e he hnl P hP'⟩
      · intro q hq
        cases first with
        | none =>
          obtain rfl := Option.some.inj hq
          refine ⟨bl d.toBytes, List.prefix_rfl, hu, fun hpre => ?_, ?_⟩
          · exact hu _ (List.mem_append_right _ (List.mem_singleton_self _)) _ rfl
              (hpre.trans (by rw [bl_observe3_base]; exact List.prefix_append _ _))
          · rw [ByteZk.bl_digest_length]
            exact h32
        | some q0 =>
          obtain rfl := Option.some.inj hq
          obtain ⟨A', h1, h2, h3, h4⟩ := hf.1 q0 rfl
          refine ⟨A', h1, fun e he P hP' hAP => ?_, h3, h4⟩
          by_cases hnl : e ∈ l
          · exact h2 e hnl P hP' hAP
          · rw [hKw e he hnl P hP', bl_observe3_base] at hAP
            exact h3 (List.prefix_of_prefix_length_le hAP (List.prefix_append _ _) h4)
      · intro q hq
        cases first with
        | none =>
          obtain rfl := Option.some.inj hq
          exact ⟨rfl, .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            List.prefix_refl _⟩, Or.inr ⟨d, 1, le_rfl, rfl, fun hnc => hd.2 (hw.nc d hnc)⟩⟩
        | some q0 =>
          obtain rfl := Option.some.inj hq
          obtain ⟨hex, hch0, hal⟩ := hf.2 q0 rfl
          exact ⟨hex, hch0.mono (List.prefix_append _ _), hal⟩

theorem fqp_powCheckMO (hw : WOk W pre) (bits fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    {s : ChallengerState} {l : Log ByteAns} (hl : LInv sep pre l) (hs : SInv sep pre l s) :
    FQP (GoodW W) (powCheckMO sep bits fuel s) l fun r l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInv sep pre l' r.2.2 := by
  unfold powCheckMO
  simp only [hs.ex, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hb
  · exact FQP.pure ⟨hl, TExt.refl l, hs⟩
  · obtain ⟨A, hA, hu⟩ := hs.anch
    have hf : FirstOk sep pre s none l :=
      ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩
    exact fqp_grindCheckMO hw hA (pow_hdist fuel hfuel) fuel 0 none l (by omega) (fun _ => rfl)
      hl hs.chain (fun e he P hP hAP => absurd hAP (hu e he P hP)) hf

end Challenger

/-! ## The phases of the memoized code -/

section Phases

variable {nF H L : ℕ} {pre : List UInt8} {W : Finset Digest}

/-- The initial transcript input is at least as long as a digest: it ends with the digest of the
circuits. -/
theorem len_init (k : Wire.ZkKey) : 32 ≤ (bl (v6ZkSingleInit k).input).length := by
  have e : (v6ZkSingleInit k).input = (((ChallengerState.new (v6ZkSeed k)).observe3
      (observeNat 3)).observe3 (observeNat 2)).input ++ k.key.vkDigest.toBytes := rfl
  rw [e, bl_append, List.length_append, ByteZk.bl_digest_length]
  omega

theorem unc_of_nExt_nil {l : Log ByteAns} {sep : DomainSep} (h : NExt sep [] l)
    (A : List UInt8) : Unc sep A l :=
  Unc.next (fun _ he => absurd he List.not_mem_nil) h

/-- **The STARK part from the empty log**: fresh keys, ending in the state invariant with only
the coordinates of tapes `0, 1, 2` used. -/
theorem fqp_starkRunMO (hw : WOk W pre) (pk : ProvingKey)
    (hpre : pre = bl (v6ZkSingleInit pk.pub.key).input) (alg : HidingAlg) (claims : Claims)
    (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ)) {h LS NN : ℕ}
    (hs : StarkTreesOk alg H L h LS NN) :
    FQP (GoodW W) (starkRunMO pk alg (saltsOf σ) claims) [] fun p l' =>
      LInv .v6ZkSingle pre l' ∧ SInv .v6ZkSingle pre l' p.1.state ∧
        ∀ c, LeafUsed .v6ZkSingle σ l' c → c.1.val < 3 := by
  subst hpre
  unfold starkRunMO
  refine (fqp_saltedCommitTO saltedEntriesBytes saltedEntriesBytes_snoc hs.stage1.ne
    hs.stage1.fit hinj ⟨0, by omega⟩ (lInv_nil (pre := bl (v6ZkSingleInit pk.pub.key).input))
    fun c hc => absurd hc (by rintro ⟨e, he, -⟩; exact absurd he List.not_mem_nil)).bind
    fun c1 l₁ h₁ => ?_
  obtain ⟨hl₁, hn₁, hb₁⟩ := h₁
  have hs₀ : SInv .v6ZkSingle (bl (v6ZkSingleInit pk.pub.key).input) l₁
      (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1.1 claims)) := by
    have hc := bl_obs3_prefix (firstMsg pk.pub c1.1 claims) (v6ZkSingleInit pk.pub.key)
    refine ⟨(obs3_exhausted _ _).trans (v6ZkSingleInit_exhausted _), .inl hc,
      ⟨_, hc, unc_of_nExt_nil hn₁ _⟩, Or.inl (obs3_output_ne_nil ?_ _)⟩
    simp [firstMsg]
  refine (fqp_lookupChallengesO hw hl₁ hs₀).bind fun lc l₂ h₂ => ?_
  obtain ⟨hl₂, ht₂, hs₂⟩ := h₂
  refine (fqp_saltedCommitTO saltedEntriesBytes saltedEntriesBytes_snoc (hs.stage2 _ _).ne
    (hs.stage2 _ _).fit hinj ⟨1, by omega⟩ hl₂
    fun c hc => hb₁ c (leafUsed_of_text ht₂ hc)).bind fun c2 l₃ h₃ => ?_
  obtain ⟨hl₃, hn₃, hb₃⟩ := h₃
  refine (fqp_sampleExt3O hw hl₃ ((hs₂.next hn₃).obs3 _)).bind fun alpha l₄ h₄ => ?_
  obtain ⟨hl₄, ht₄, hs₄⟩ := h₄
  refine (fqp_saltedCommitTO saltedEntriesBytes saltedEntriesBytes_snoc (hs.quotient _ _ _).ne
    (hs.quotient _ _ _).fit hinj ⟨2, by omega⟩ hl₄
    fun c hc => hb₃ c (leafUsed_of_text ht₄ hc)).bind fun c3 l₅ h₅ => ?_
  obtain ⟨hl₅, hn₅, hb₅⟩ := h₅
  exact (fqp_sampleExt3O hw hl₅ ((hs₄.next hn₅).observe3 _)).bind fun _ _ h₆ =>
    FQP.pure ⟨h₆.1, h₆.2.2, fun c hc => hb₅ c (leafUsed_of_text h₆.2.1 hc)⟩

/-- Round `i < nF` of the folding phase, its tree on tape `i + 3`. -/
theorem fqp_friStepMO (hw : WOk W pre) {hF LSF NNF : ℕ} (alg : HidingAlg) (σ : SaltRnd nF H L)
    (hinj : Function.Injective (flatSalt σ)) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel i : ℕ) (hfuel : fuel < Goldilocks.order)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) (hi : i < nF)
    (hT : TreeOkG [alg.friRound ch sched r.betas i] H L hF LSF NNF) {l : Log ByteAns}
    (hl : LInv .v6ZkSingle pre l) (hs : SInv .v6ZkSingle pre l r.state)
    (hb : ∀ c, LeafUsed .v6ZkSingle σ l c → c.1.val < i + 3) :
    FQP (GoodW W) (friStepMO alg (saltsOf σ) ch sched bits fuel i r) l fun p l' =>
      LInv .v6ZkSingle pre l' ∧ SInv .v6ZkSingle pre l' p.1.state ∧
        ∀ c, LeafUsed .v6ZkSingle σ l' c → c.1.val < i + 4 := by
  unfold friStepMO
  rw [saltsOf_fri_of_lt σ hi]
  refine (fqp_saltedCommitTO saltedExt3EntriesBytes saltedExt3EntriesBytes_snoc hT.ne hT.fit
    hinj ⟨i + 3, by omega⟩ hl hb).bind fun ct l₁ h₁ => ?_
  obtain ⟨hl₁, hn₁, hb₁⟩ := h₁
  refine (fqp_powCheckMO hw bits fuel hfuel hl₁ ((hs.next hn₁).observe3 _)).bind
    fun pw l₂ h₂ => ?_
  obtain ⟨hl₂, ht₂, hs₂⟩ := h₂
  exact (fqp_sampleExt3O hw hl₂ hs₂).bind fun _ _ h₃ =>
    FQP.pure ⟨h₃.1, h₃.2.2, fun c hc => hb₁ c (leafUsed_of_text ht₂ (leafUsed_of_text h₃.2.1 hc))⟩

theorem fqp_friRunMO (hw : WOk W pre) {hF LSF NNF : ℕ} (alg : HidingAlg) (σ : SaltRnd nF H L)
    (hinj : Function.Injective (flatSalt σ)) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel : ℕ) (hfuel : fuel < Goldilocks.order) (s : ChallengerState)
    (hFr : FriTreesOk alg H L hF LSF NNF) :
    ∀ (i : ℕ) (l : Log ByteAns), i ≤ nF → LInv .v6ZkSingle pre l →
      SInv .v6ZkSingle pre l s → (∀ c, LeafUsed .v6ZkSingle σ l c → c.1.val < 3) →
      FQP (GoodW W) (friRunMO alg (saltsOf σ) ch sched bits fuel s i) l fun p l' =>
        LInv .v6ZkSingle pre l' ∧ SInv .v6ZkSingle pre l' p.1.state ∧
          ∀ c, LeafUsed .v6ZkSingle σ l' c → c.1.val < i + 3
  | 0, l, _, hl, hs, hb => FQP.pure ⟨hl, hs, fun c hc => by have := hb c hc; omega⟩
  | i + 1, l, hi, hl, hs, hb =>
    (fqp_friRunMO hw alg σ hinj ch sched bits fuel hfuel s hFr i l (by omega) hl hs hb).bind
      fun rl _ hrl => (fqp_friStepMO hw alg σ hinj ch sched bits fuel i hfuel rl.1 (by omega)
        (hFr ch sched rl.1.betas i) hrl.1 hrl.2.1 hrl.2.2).bind fun _ _ hrt =>
          FQP.pure ⟨hrt.1, hrt.2.1, fun c hc => by have := hrt.2.2 c hc; omega⟩

/-- **The FRI part**, with at most `nF` rounds. -/
theorem fqp_friOutMO (hw : WOk W pre) {hF LSF NNF : ℕ} (params : FriParams) (alg : HidingAlg)
    (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ)) (ch : StarkChal) (fuel : ℕ)
    (hfuel : fuel < Goldilocks.order) (claims : Array (CommitmentOpening Ext Digest))
    (s : ChallengerState) (hFr : FriTreesOk alg H L hF LSF NNF)
    (hn : (scheduleOfShape params (claimShape claims)).length ≤ nF) {l : Log ByteAns}
    (hl : LInv .v6ZkSingle pre l) (hs : SInv .v6ZkSingle pre l s)
    (hb : ∀ c, LeafUsed .v6ZkSingle σ l c → c.1.val < 3) :
    FQP (GoodW W) (friOutMO params alg (saltsOf σ) ch fuel claims s) l fun _ l' =>
      LInv .v6ZkSingle pre l' := by
  unfold friOutMO
  refine (fqp_scheduleO hw _ _ hl (hs.obs3 _)).bind fun sched l₁ h₁ => ?_
  obtain ⟨hl₁, ht₁, hs₁⟩ := h₁
  refine (fqp_friRunMO hw alg σ hinj ch sched.1 _ fuel hfuel sched.2 hFr _ l₁ hn hl₁ hs₁
    fun c hc => hb c (leafUsed_of_text ht₁ hc)).bind fun rr l₂ h₂ => ?_
  obtain ⟨hl₂, hs₂, -⟩ := h₂
  refine (fqp_powCheckMO hw _ fuel hfuel hl₂ (hs₂.obs3 _)).bind fun pq l₃ h₃ => ?_
  exact (fqp_sampleIndicesO hw _ _ _ l₃ h₃.1 h₃.2.2).bind fun _ _ h₄ => FQP.pure h₄.1

end Phases

/-! ## The excluded digests and the memoized code -/

section Code

variable {nF H L : ℕ}

/-- The digests whose four sampled words are all non-canonical. -/
@[irreducible] noncomputable def ncSet : Finset Digest :=
  (Fintype.piFinset fun _ : Fin 4 => ChallengerUniform.noncanonical).map
    digestWords.symm.toEmbedding

theorem mem_ncSet {d : Digest} : d ∈ ncSet ↔ NC d := by
  unfold ncSet NC
  rw [Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [Goldilocks.ofCanonical?_eq_none_iff, digestWords_apply]
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- `(2 ^ 32 - 1) ^ 4` digests have four non-canonical words. -/
theorem card_ncSet : ncSet.card = (2 ^ 32 - 1) ^ 4 := by
  unfold ncSet
  rw [Finset.card_map, Fintype.card_piFinset, ChallengerUniform.card_noncanonical]
  simp

/-- **The excluded digests**: the one that starts the initial transcript input, and those whose
four sampled words are all non-canonical. -/
@[irreducible] noncomputable def W0 (pk : ProvingKey) : Finset Digest :=
  insert (digestAt (bl (v6ZkSingleInit pk.pub.key).input)) ncSet

/-- **At most `1 + (2 ^ 32 - 1) ^ 4` excluded digests.** -/
theorem card_W0_le (pk : ProvingKey) : (W0 pk).card ≤ 1 + (2 ^ 32 - 1) ^ 4 := by
  unfold W0
  refine (Finset.card_insert_le _ _).trans ?_
  rw [card_ncSet]
  omega

theorem wOk_W0 (pk : ProvingKey) : WOk (W0 pk) (bl (v6ZkSingleInit pk.pub.key).input) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, len_init _⟩
  · unfold W0
    rw [Finset.mem_insert]
    exact Or.inr (mem_ncSet.mpr hd)
  · unfold W0
    rw [Finset.mem_insert]
    exact Or.inl (digestAt_eq hd).symm

/-- **The memoized code has fresh queries from good answers**, for an algebraic part with
`MemoShape`, at most `nF` rounds, a table that covers the fixed tree and pairwise distinct salts
at distinct coordinates. -/
theorem fqp_codeK (pk : ProvingKey) (fuel : ℕ) (hfuel : fuel < Goldilocks.order) (st : KStmt)
    (alg : HidingAlg) (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ))
    {h LS NN hF LSF NNF nR TS : ℕ} (hs : MemoShape pk alg H L h LS NN hF LSF NNF nR TS)
    (hnR : nR ≤ nF) (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    FQP (GoodW (W0 pk)) (codeK pk fuel st alg (saltsOf σ)) [] fun _ _ => True := by
  have hw := wOk_W0 pk
  have key : FQP (GoodW (W0 pk)) (hidingSingleProofMOWith pk alg (saltsOf σ) st.1 fuel st.2) []
      fun _ _ => True := by
    unfold hidingSingleProofMOWith
    refine (fqp_starkRunMO hw pk rfl alg st.1 σ hinj hs.stark).withRun.bind fun p l₁ hp => ?_
    refine (fqp_friOutMO hw pk.pub.sys.fri alg σ hinj p.1.ch fuel hfuel _ p.1.state hs.fri
      ((hs.shape p.1).1.trans hnR) hp.1.1 hp.1.2.1 hp.1.2.2).withRun.bind fun q l₂ hq => ?_
    have hi := qb_zero_phaseInputs' pk alg (saltsOf σ) st.1 fuel st.2 _ _ hs.inputs hfx hp.2
      hq.2
    have hr := qb_zero_phaseRounds' pk alg (saltsOf σ) fuel p _ hs.rounds hq.2
    exact (fqp_of_queryBound_zero hi l₂).bind fun _ l₃ _ =>
      (fqp_of_queryBound_zero hr l₃).bind fun _ _ _ => FQP.pure trivial
  unfold codeK HidingProverKeyed.hidingSingleProveMOWith
  exact key.bind fun _ _ _ => FQP.pure trivial

end Code

/-! ## Freshness of the layout run -/

section Layout

open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Polynomial

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **`LayoutFresh` of the memoized code** at the loss
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · |W0 pk| / |Digest|`, for every layout whose
algebraic parts have `MemoShape` with at most `nF` rounds and at most `N ≤ B` queries, under a
relation whose statements carry a covering table. The layout may depend on the stream: outside
the bad event `BadSO (W0 pk)` the run is fresh for every layout. -/
theorem layoutFresh_memo (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (hfuel : fuel < Goldilocks.order) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B
      ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * (((W0 pk).card : ℝ) / Fintype.card Digest)) := by
  intro s wt hP
  refine le_trans (avg_mono fun σω => ?_) (avg_ind_badSO_le (W0 pk))
  by_cases hb : BadSO (W0 pk) σω.1 σω.2
  · refine avg_le_of_le fun r => (ByteZk.ind_le_one _).trans (le_of_eq ?_)
    unfold DecodeZk.ind
    simp [hb]
  · simp only [BadSO, not_or, not_not, not_exists] at hb
    obtain ⟨h1, h2, h3⟩ := hb
    refine avg_le_of_le fun r => le_of_eq_of_le (DecodeZk.ind_of_not (not_not.mpr ?_))
      (DecodeZk.ind_nonneg _)
    exact progFresh_ofFn_of_FQP (W0 pk) (hq s _ _ σω.1) hNB
      (fqp_codeK pk fuel hfuel s _ σω.1 h1 (hs _ _ _) hnR (hcov s wt hP.1)) h2 h3

/-- **`LayoutFresh` for the relation of the whole proof** at the explicit loss
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · (1 + (2 ^ 32 - 1) ^ 4) / |Digest|`. -/
theorem layoutFresh_wholeRel (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec V
      lay pub nF H L B
      ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * (((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest)) := by
  intro s wt hP
  refine (layoutFresh_memo C₀ NumOf _ pk fuel hfuel algOf dummy toC dec V lay pub hs hnR
    (fun _ _ h => h.2.1) hq hNB s wt hP).trans ?_
  have hc : ((W0 pk).card : ℝ) ≤ ((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast card_W0_le pk
  gcongr

end Layout

end Cryptix.CertiFRI.Zk.WholeProof
