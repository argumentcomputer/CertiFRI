import Cryptix.CertiFRI.Stark.StatementExact
import CryptixProofs.CertiFRI.Exec.Stark.StatementField

/-!
# Exact lookup balance from separated signatures

Lookup balance in the field is balance by fingerprint polynomial: `TableBalanceBy hornerPoly`.
The polynomial `∑ m_i X ^ i` of a message determines its entries, but not its length: `m` and
`m ++ [0, …, 0]` have the same polynomial. This file shows that the signature check of
`Cryptix/CertiFRI/Stark/StatementExact.lean` restores balance message by message.

## Signatures and messages

A message `m : List K` **matches** a signature `σ : Array (Option F)` through `ι : F → K`
(`MatchesSig`) when it has length `σ.size` and is `ι c` at every position where `σ` has `some c`.
Every message a lookup sends matches the signature of the lookup, since a constant node evaluates
to its constant; a claim or a message of the batch matches the signature of its arguments.

For `ι` that reads `==` as equality of images and sends `0` to `0`, separated signatures tell
their messages apart (`eq_of_sigSep`). Let `m` match `s` and `m'` match `l`, with the same
polynomial, so `m_i = m'_i` at every position, reading past the end of a list as `0`. If
`s.size = l.size`, the lengths agree and `m = m'`. Otherwise, with `s` the shorter, a position
`i < s.size` with constants `x ≢ y` gives `ι x = m_i = m'_i = ι y`, and a position
`s.size ≤ i < l.size` with a constant `y ≢ 0` gives `ι y = m'_i = m_i = 0`; both contradict `==`.

## Balance

Let every message of the senders `S` and the receivers `T` match a signature of a list `sigs`, and
`m` match a signature exact for `sigs` (separated from each of them). Then a message of `S` or `T`
has the polynomial of `m` exactly when it is `m`, so the counts by polynomial at `hornerPoly m` are
the counts by message at `m` (`exact_of_tableBalanceFp`). When every message matches, besides, an
exact signature, the polynomial is injective on the messages and table balance by polynomial is
table balance by message (`tableBalanceBy_id_of_exactIn`).

For a batch, every lookup message, claim and message matches its own signature, and a signature
of `statementSigs` that agrees with it entry by entry (`matchesSig_batchItemsJT`); the check
`statementExactOk` makes all the own signatures exact. Balance by polynomial of the senders and the
table receivers of a batch is then exact integer table balance by message
(`tableBalanceBy_id_batchItemsJT`), the conclusion `tableBalance_batchItemsJ_of_checks` draws
from the channel checks.

## Contents

* `MatchesSig`, `matchesSig_of_sigEqv`, `exists_mem_addSigs`: messages of a signature, and the
  signatures each added once up to `sigEqv`.
* `hornerPoly_ne_of_sigSepLe`, `eq_of_sigSep`: separated signatures tell messages apart.
* `ExactIn`, `exact_of_tableBalanceFp`, `tableBalanceBy_id_of_exactIn`,
  `tableBalanceBy_id_of_exact`: balance by message from balance by polynomial.
* `matchesSig_argsSig`, `matchesSig_lookupSig`, `mem_circuits_of_mem_lookups`: the signatures
  of known arguments and of lookups.
* `matchesSig_batchItemsJT`, `exactIn_batchItemsJT`, `tableBalanceBy_id_batchItemsJT`,
  `exact_lookup_of_tableBalanceFp`: the batch.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark Polynomial

variable {F K D : Type}

/-! ## Messages of a signature -/

section Match

/-- **A message matches a signature** through `ι`: it has one entry per entry of the signature,
and the image of the constant at every position where the signature has one. -/
def MatchesSig (ι : F → K) (σ : Array (Option F)) (m : List K) : Prop :=
  m.length = σ.size ∧ ∀ (i : ℕ) (c : F), σ[i]? = some (some c) → m[i]? = some (ι c)

variable [BEq F] {ι : F → K}

/-- A message of a signature matches every signature that agrees with it entry by entry. -/
theorem matchesSig_of_sigEqv (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {σ τ : Array (Option F)} (h : sigEqv σ τ = true) {m : List K} (hm : MatchesSig ι σ m) :
    MatchesSig ι τ m := by
  obtain ⟨hs, hr⟩ := Array.isEqv_iff_rel.mp h
  refine ⟨hm.1.trans hs, fun i c hc => ?_⟩
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hc
  have hi' : i < σ.size := hs ▸ hi
  have hr' := hr i hi'
  simp only [he] at hr'
  cases hσ : σ[i] with
  | none =>
    rw [hσ] at hr'
    cases hr'
  | some x =>
    rw [hσ] at hr'
    rw [hm.2 i x (by rw [Array.getElem?_eq_getElem hi', hσ]), (hbeq x c).mp hr']

/-- A signature of a list stays in it when another is inserted. -/
theorem mem_insertSig_of_mem {sigs : List (Array (Option F))} {σ τ : Array (Option F)}
    (h : τ ∈ sigs) : τ ∈ insertSig sigs σ := by
  unfold insertSig
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-- A signature of a list stays in it when others are added. -/
theorem mem_addSigs_of_mem {τ : Array (Option F)} :
    ∀ {sigs : List (Array (Option F))} (new : List (Array (Option F))), τ ∈ sigs →
      τ ∈ addSigs sigs new
  | _, [], h => h
  | _, _ :: new, h => mem_addSigs_of_mem (sigs := insertSig _ _) new (mem_insertSig_of_mem h)

/-- After inserting a signature, a message of it matches a signature of the list. -/
theorem exists_mem_insertSig (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    (sigs : List (Array (Option F))) {σ : Array (Option F)} {m : List K}
    (hm : MatchesSig ι σ m) : ∃ τ ∈ insertSig sigs σ, MatchesSig ι τ m := by
  unfold insertSig
  split
  · next h =>
    obtain ⟨τ, hτ, he⟩ := List.any_eq_true.mp h
    exact ⟨τ, hτ, matchesSig_of_sigEqv hbeq he hm⟩
  · exact ⟨σ, List.mem_cons_self, hm⟩

/-- **The signatures added once still cover the messages.** A message of a signature of `new`
matches a signature of `addSigs sigs new`. -/
theorem exists_mem_addSigs (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b) {σ : Array (Option F)}
    {m : List K} (hm : MatchesSig ι σ m) :
    ∀ {sigs : List (Array (Option F))} {new : List (Array (Option F))}, σ ∈ new →
      ∃ τ ∈ addSigs sigs new, MatchesSig ι τ m
  | _, [], h => absurd h List.not_mem_nil
  | sigs, a :: new, h => by
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨τ, hτ, hτm⟩ := exists_mem_insertSig hbeq sigs hm
      exact ⟨τ, mem_addSigs_of_mem (sigs := insertSig sigs σ) new hτ, hτm⟩
    · exact exists_mem_addSigs hbeq hm (sigs := insertSig sigs a) h

end Match

/-! ## Separated signatures tell messages apart -/

section Sep

variable [BEq F] [Zero F] [Semiring K] {ι : F → K}

/-- **The shorter signature against the longer.** Messages of signatures that pass `sigSepLe`
have different polynomials. -/
theorem hornerPoly_ne_of_sigSepLe (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b) (h0 : ι 0 = 0)
    {s l : Array (Option F)} (h : sigSepLe s l = true) {m m' : List K} (hm : MatchesSig ι s m)
    (hm' : MatchesSig ι l m') : hornerPoly m ≠ hornerPoly m' := by
  intro hp
  have hget := getD_eq_of_hornerPoly_eq hp
  unfold sigSepLe at h
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    split at hi
    · next x y hx hy =>
      have e := hget i
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hm.2 i x hx, hm'.2 i y hy,
        Option.getD_some, Option.getD_some] at e
      simp [(hbeq x y).mpr e] at hi
    · cases hi
  · obtain ⟨i, hi, hy⟩ := List.any_eq_true.mp h
    rw [List.mem_range'_1] at hi
    split at hy
    · next y hy' =>
      have e := hget i
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hm'.2 i y hy',
        List.getElem?_eq_none (by rw [hm.1]; exact hi.1), Option.getD_some,
        Option.getD_none] at e
      simp [(hbeq y 0).mpr (by rw [h0]; exact e.symm)] at hy
    · cases hy

/-- **Separated signatures tell messages apart.** A message of `σ` and a message of `σ'` with the
same polynomial are equal when `σ` and `σ'` are separated. -/
theorem eq_of_sigSep (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b) (h0 : ι 0 = 0)
    {σ σ' : Array (Option F)} (h : sigSep σ σ' = true) {m m' : List K} (hm : MatchesSig ι σ m)
    (hm' : MatchesSig ι σ' m') (hp : hornerPoly m = hornerPoly m') : m = m' := by
  unfold sigSep at h
  split at h
  · next hs => exact hornerPoly_inj_of_length_eq (by rw [hm.1, hm'.1, hs]) hp
  · split at h
    · exact absurd hp (hornerPoly_ne_of_sigSepLe hbeq h0 h hm hm')
    · exact absurd hp.symm (hornerPoly_ne_of_sigSepLe hbeq h0 h hm' hm)

end Sep

/-! ## Balance by message -/

section Balance

variable [BEq F] [Zero F] [Ring K] {ι : F → K}

/-- A message matches a signature exact for `sigs`, and a signature of `sigs`. -/
def ExactIn (ι : F → K) (sigs : List (Array (Option F))) (m : List K) : Prop :=
  (∃ σ, exactSigOk sigs σ = true ∧ MatchesSig ι σ m) ∧ ∃ σ ∈ sigs, MatchesSig ι σ m

open Classical in
/-- **Exact counts for the messages of an exact signature.** Let every message of the senders `S`
and the receivers `T` match a signature of `sigs`, and `S`, `T` satisfy table balance by
polynomial. For a message `m` of a signature exact for `sigs`, the net count of `m` among the
senders is the net count of its polynomial, a nonzero one makes `m` the message of a receiver, and
the receivers of `m` have multiplicities summing to minus its image. -/
theorem exact_of_tableBalanceFp (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b) (h0 : ι 0 = 0)
    {sigs : List (Array (Option F))} {S : List (ℤ × List K)} {T : List (K × List K)}
    (hS : ∀ s ∈ S, ∃ σ ∈ sigs, MatchesSig ι σ s.2) (hT : ∀ t ∈ T, ∃ σ ∈ sigs, MatchesSig ι σ t.2)
    (h : TableBalanceBy hornerPoly S T) {σ : Array (Option F)} (hσ : exactSigOk sigs σ = true)
    {m : List K} (hm : MatchesSig ι σ m) :
    netBy id S m = netBy hornerPoly S (hornerPoly m) ∧ (netBy id S m ≠ 0 → ∃ t ∈ T, t.2 = m) ∧
      ((T.filter fun t => t.2 = m).map Prod.fst).sum = -((netBy id S m : ℤ) : K) := by
  have key : ∀ x, (∃ σ' ∈ sigs, MatchesSig ι σ' x) → (hornerPoly x = hornerPoly m ↔ x = m) := by
    rintro x ⟨σ', hσ', hx⟩
    exact ⟨fun hp => (eq_of_sigSep hbeq h0 (List.all_eq_true.mp hσ σ' hσ') hm hx hp.symm).symm,
      fun e => e ▸ rfl⟩
  have hnet : netBy id S m = netBy hornerPoly S (hornerPoly m) := by
    unfold netBy
    congr 2
    exact List.filter_congr fun s hs => by simp [key s.2 (hS s hs)]
  refine ⟨hnet, fun hne => ?_, ?_⟩
  · obtain ⟨t, ht, hp⟩ := h.mem _ (hnet ▸ hne)
    exact ⟨t, ht, (key t.2 (hT t ht)).mp hp⟩
  · rw [hnet, ← h.sum]
    congr 2
    exact List.filter_congr fun t ht => by simp [key t.2 (hT t ht)]

/-- **Balance by message from balance by polynomial.** If every message of the senders `S` and
the receivers `T` matches a signature exact for `sigs` and a signature of `sigs`, table balance by
polynomial is table balance by message. -/
theorem tableBalanceBy_id_of_exactIn (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b) (h0 : ι 0 = 0)
    {sigs : List (Array (Option F))} {S : List (ℤ × List K)} {T : List (K × List K)}
    (hS : ∀ s ∈ S, ExactIn ι sigs s.2) (hT : ∀ t ∈ T, ExactIn ι sigs t.2)
    (h : TableBalanceBy hornerPoly S T) : TableBalanceBy id S T :=
  h.id_of_injOn (A := {m | ExactIn ι sigs m}) hS hT fun m hm m' hm' hp => by
    obtain ⟨⟨σ, hσ, hmσ⟩, -⟩ := hm
    obtain ⟨-, σ', hσ', hmσ'⟩ := hm'
    exact eq_of_sigSep hbeq h0 (List.all_eq_true.mp hσ σ' hσ') hmσ hmσ' hp

/-- **Balance by message from balance by polynomial**, for messages that all match signatures of
`sigs` exact for `sigs`. -/
theorem tableBalanceBy_id_of_exact (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b) (h0 : ι 0 = 0)
    {sigs : List (Array (Option F))} {S : List (ℤ × List K)} {T : List (K × List K)}
    (hS : ∀ s ∈ S, ∃ σ ∈ sigs, exactSigOk sigs σ = true ∧ MatchesSig ι σ s.2)
    (hT : ∀ t ∈ T, ∃ σ ∈ sigs, exactSigOk sigs σ = true ∧ MatchesSig ι σ t.2)
    (h : TableBalanceBy hornerPoly S T) : TableBalanceBy id S T := by
  have hE : ∀ x, (∃ σ ∈ sigs, exactSigOk sigs σ = true ∧ MatchesSig ι σ x) → ExactIn ι sigs x :=
    fun _ ⟨σ, hσ, hex, hx⟩ => ⟨⟨σ, hex, hx⟩, σ, hσ, hx⟩
  exact tableBalanceBy_id_of_exactIn hbeq h0 (fun s hs => hE _ (hS s hs))
    (fun t ht => hE _ (hT t ht)) h

end Balance

/-! ## The signatures of lookups and arguments -/

section Lookups

/-- Known arguments match their signature. -/
theorem matchesSig_argsSig (ι : F → K) (args : Array F) :
    MatchesSig ι (argsSig args) (args.toList.map ι) := by
  refine ⟨by simp [argsSig], fun i c hc => ?_⟩
  simp only [argsSig, Array.getElem?_map, Option.map_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  rw [List.getElem?_map, Array.getElem?_toList, hx, Option.map_some]

/-- **A lookup sends messages of its signature**: on any row, a constant argument evaluates to its
constant. -/
theorem matchesSig_lookupSig [CommRing K] (ι : F → K) (nodes : Array (Node F)) (l : Lookup)
    (v : RowValues K) :
    MatchesSig ι (lookupSig nodes l) (l.args.toList.map fun a => (sweep ι nodes v).getD a 0) := by
  refine ⟨by simp [lookupSig], fun i c hc => ?_⟩
  simp only [lookupSig, Array.getElem?_map, Option.map_eq_some_iff] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · next c' hnode =>
    cases hc
    rw [List.getElem?_map, Array.getElem?_toList, ha, Option.map_some,
      getD_sweep_const ι nodes v hnode]
  · cases hc

/-- A circuit read by position that has a lookup is a circuit of the system: out of range it is
the default circuit, which has none. -/
theorem mem_circuits_of_mem_lookups {sys : System F D} {i : ℕ} {l : Lookup}
    (hl : l ∈ (sys.circuits.getD i default).graph.lookups) :
    sys.circuits.getD i default ∈ sys.circuits := by
  rw [Array.getD_eq_getD_getElem?] at hl ⊢
  cases hi : sys.circuits[i]? with
  | none =>
    rw [hi, Option.getD_none] at hl
    have he : (default : Circuit F).graph.lookups = #[] := by with_unfolding_all rfl
    rw [he] at hl
    exact absurd hl (Array.not_mem_empty l)
  | some c =>
    rw [Option.getD_some]
    exact Array.mem_of_getElem? hi

end Lookups

end Cryptix.CertiFRI.Stark.Model

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Polynomial

variable {F EF D K : Type}

/-! ## The batch -/

section Batch

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] in
/-- Every lookup message, claim and message of a batch matches its own signature: that of its
lookup, of a claim or of a message of the batch. -/
theorem matchesSig_batchItemsJT_list (recv : Circuit F → Lookup → Bool) (pre : BatchPreamble F D)
    (sel : Selection (K := K) sys) :
    ∀ it ∈ batchItemsJT M sys recv pre sel,
      ∃ σ ∈ statementSigList sys (preambleClaims pre) pre.messages,
        MatchesSig M.base.toModel σ it.2.2 := by
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨e, he, hit⟩ := List.mem_flatMap.mp hit
    have hhdr : e.1 ∈ pre.headers :=
      Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      refine ⟨argsSig c, ?_, matchesSig_argsSig _ c⟩
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ?_))
      exact Array.mem_toList_iff.mpr (Array.mem_flatMap.mpr ⟨e.1, hhdr, Array.mem_toList_iff.mp hc⟩)
    · obtain ⟨p, -, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨r, -, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
      have hc := mem_circuits_of_mem_lookups (Array.mem_toList_iff.mp hl)
      refine ⟨lookupSig (sys.circuits.getD p.1 default).graph.nodes l, ?_,
        matchesSig_lookupSig _ _ _ _⟩
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨_, Array.mem_toList_iff.mpr hc, List.mem_map_of_mem hl⟩))
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    exact ⟨argsSig m.args, List.mem_append_right _ (List.mem_map_of_mem hm),
      matchesSig_argsSig _ m.args⟩

omit [DecidableEq K] in
/-- **Every message of a batch matches a signature of `statementSigs`**, for any classification
and selection. -/
theorem matchesSig_batchItemsJT (recv : Circuit F → Lookup → Bool) (pre : BatchPreamble F D)
    (sel : Selection (K := K) sys) :
    ∀ it ∈ batchItemsJT M sys recv pre sel,
      ∃ σ ∈ statementSigs sys (preambleClaims pre) pre.messages,
        MatchesSig M.base.toModel σ it.2.2 := by
  intro it hit
  obtain ⟨σ, hσ, hm⟩ := matchesSig_batchItemsJT_list recv pre sel it hit
  exact exists_mem_addSigs M.base.beq_iff hm hσ

omit [DecidableEq K] in
/-- **Every message of a batch that passes `statementExactOk` is `ExactIn` the signatures of
the batch.** -/
theorem exactIn_batchItemsJT {pre : BatchPreamble F D}
    (hstmt : statementExactOk sys (preambleClaims pre) pre.messages = true)
    (recv : Circuit F → Lookup → Bool) (sel : Selection (K := K) sys) :
    ∀ it ∈ batchItemsJT M sys recv pre sel,
      ExactIn M.base.toModel (statementSigs sys (preambleClaims pre) pre.messages) it.2.2 := by
  intro it hit
  obtain ⟨σ, hσ, hm⟩ := matchesSig_batchItemsJT_list recv pre sel it hit
  exact ⟨⟨σ, List.all_eq_true.mp hstmt σ hσ, hm⟩, matchesSig_batchItemsJT recv pre sel it hit⟩

omit [DecidableEq K] in
/-- The messages of the senders of a lift are messages of the tagged list. -/
private theorem mem_of_senders {tl : List (Bool × K × List K)} {S : List (ℤ × List K)}
    (hS : S.map (fun it => ((it.1 : K), it.2)) = sendersOf tl) :
    ∀ s ∈ S, ∃ it ∈ tl, it.2.2 = s.2 := by
  intro s hs
  have h : ((s.1 : K), s.2) ∈ sendersOf tl := by
    rw [← hS]
    exact List.mem_map_of_mem (f := fun it : ℤ × List K => ((it.1 : K), it.2)) hs
  obtain ⟨it, hit, he⟩ := List.mem_map.mp h
  exact ⟨it, List.mem_of_mem_filter hit, congrArg Prod.snd he⟩

omit [Field K] [DecidableEq K] in
/-- The receivers of a tagged list are items of it. -/
private theorem mem_of_receivers {tl : List (Bool × K × List K)} :
    ∀ t ∈ receiversOf tl, ∃ it ∈ tl, it.2 = t := by
  intro t ht
  obtain ⟨it, hit, he⟩ := List.mem_map.mp ht
  exact ⟨it, List.mem_of_mem_filter hit, he⟩

omit [DecidableEq K] in
/-- **Exact table balance of a batch from the signature check.** If the key and the public
statement of a batch pass `statementExactOk`, and the integer lift `S` of the senders and the
table receivers of the batch satisfy table balance by polynomial, they satisfy table balance by
message: every message the senders send with a nonzero net integer count is the message of a
receiver, and the receivers of each message have multiplicities summing in the field to minus the
image of its net count. -/
theorem tableBalanceBy_id_batchItemsJT {pre : BatchPreamble F D}
    (hstmt : statementExactOk sys (preambleClaims pre) pre.messages = true)
    (recv : Circuit F → Lookup → Bool) (sel : Selection (K := K) sys) {S : List (ℤ × List K)}
    (hS : S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys recv pre sel))
    (h : TableBalanceBy hornerPoly S (receiversOf (batchItemsJT M sys recv pre sel))) :
    TableBalanceBy id S (receiversOf (batchItemsJT M sys recv pre sel)) := by
  have hE := exactIn_batchItemsJT (M := M) hstmt recv sel
  refine tableBalanceBy_id_of_exactIn (sigs := statementSigs sys (preambleClaims pre) pre.messages)
    M.base.beq_iff M.base.map_zero (fun s hs => ?_) (fun t ht => ?_) h
  · obtain ⟨it, hit, he⟩ := mem_of_senders hS s hs
    exact he ▸ hE it hit
  · obtain ⟨it, hit, he⟩ := mem_of_receivers t ht
    exact he ▸ hE it hit

/-- **Exact counts for the messages of one lookup.** For a lookup whose signature is exact for the
signatures of the batch, and the integer lift `S` of the senders and the table receivers of the
batch in table balance by polynomial, every message `m` of the signature of the lookup has the
exact counts of `exact_of_tableBalanceFp`, whatever the other lookups of the key. -/
theorem exact_lookup_of_tableBalanceFp {pre : BatchPreamble F D}
    (recv : Circuit F → Lookup → Bool) (sel : Selection (K := K) sys) {S : List (ℤ × List K)}
    (hS : S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys recv pre sel))
    (h : TableBalanceBy hornerPoly S (receiversOf (batchItemsJT M sys recv pre sel)))
    {nodes : Array (Node F)} {l : Lookup}
    (hex : exactLookupOk (statementSigs sys (preambleClaims pre) pre.messages) nodes l = true)
    {m : List K} (hm : MatchesSig M.base.toModel (lookupSig nodes l) m) :
    netBy id S m = netBy hornerPoly S (hornerPoly m) ∧
      (netBy id S m ≠ 0 → ∃ t ∈ receiversOf (batchItemsJT M sys recv pre sel), t.2 = m) ∧
      (((receiversOf (batchItemsJT M sys recv pre sel)).filter fun t => t.2 = m).map
        Prod.fst).sum = -((netBy id S m : ℤ) : K) := by
  have hM := matchesSig_batchItemsJT (M := M) recv pre sel
  obtain ⟨h1, h2, h3⟩ := exact_of_tableBalanceFp M.base.beq_iff M.base.map_zero
    (fun s hs => by
      obtain ⟨it, hit, he⟩ := mem_of_senders hS s hs
      exact he ▸ hM it hit)
    (fun t ht => by
      obtain ⟨it, hit, he⟩ := mem_of_receivers t ht
      exact he ▸ hM it hit) h hex hm
  refine ⟨h1, h2, ?_⟩
  rw [← h3]
  congr 2
  exact List.filter_congr fun t _ => by simp

end Batch

end Cryptix.CertiFRI.Exec.Stark
