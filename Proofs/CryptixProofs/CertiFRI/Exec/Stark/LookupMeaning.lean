import Cryptix.CertiFRI.Stark.LookupChannels
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain

/-!
# What the integer lookup balance of a batch says, channel by channel

The statement of a batch (`BatchStatementHolds`, `Exec/Stark/SoundnessPinnedFixed.lean`) ends
with integer lookup balance: integers `S` lifting the multiplicities of the senders among the
lookup messages of the batch (claims, batch messages, and the lookups whose multiplicity the
weight analysis bounds, `keyRecv`), integers `R` for the table receivers, and
`IntBalancedBy id (S ++ R)`, hence `sentMsgs (S ++ R) = receivedMsgs (S ++ R)`.

The integers `R` are not determined by the proof: only their sum over the receivers of one
message is pinned, in the field. The multiset equality over `S ++ R` is therefore real counting
only for messages that no receiver carries. This file states what the conclusion means:

* **sender-only channels** (`senderOnlyChan sys ch`, no table receiver of the key sends on `ch`):
  `R` has no item on `ch`, every message on `ch` has net integer count zero in `S`, and the
  multiset of the messages on `ch` that the senders push is the multiset they pull
  (`sentMsgs`/`receivedMsgs` of `S` restricted to `ch`);
* **every channel**: a message with a nonzero net count in `S` is the message of a table
  receiver, i.e. of a row of a table of some shard (`mem_receiversOf_batchItemsJT`). Nothing
  more: the count is not compared with any table multiplicity.

The channel of a message in the model is `OnChan ι ch`: its first argument is the image of the
tag and its length is the arity. Under the arity checks of `balanceKeyOk`, a lookup message is
on the channel `lookupChan` of its lookup.

## Contents

* `OnChan`: a message of the model on a channel.
* `netBy_filter`, `sentMsgs_filter`, `receivedMsgs_filter`, `netBy_eq_zero_of_forall_ne`,
  `netBy_left_eq_neg`: integer counts.
* `mem_receivers_of_netBy_ne_zero`, `senderOnly_of_intBalanced`: the meaning of integer balance
  for any tagged list of items, a predicate on messages that no receiver satisfies playing the
  part of a sender-only channel.
* `keyRecv_eq_lookupIsTable`: the executable classification of `Cryptix/CertiFRI/Stark/LookupChannels.lean`
  is `keyRecv`.
* `mem_receiversOf_batchItemsJT`, `not_onChan_of_mem_receiversOf`: the receivers of a batch are
  rows of tables, on table channels.
* `lookupMeaning_batchItemsJT`: **the meaning of the lookup conjunct**, for any selection of
  tuples (stage-1 projections, or tuples read directly).
* `BatchStatementHolds.lookupMeaning`, `BatchStatementHoldsPlain.lookupMeaning`: the same from
  the two batch statements.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

/-- **A message of the model on the channel `ch`**: its first argument is the image of the tag
`ch.1` and it has `ch.2` arguments. -/
def OnChan {F K : Type} (ι : F → K) (ch : F × ℕ) (m : List K) : Prop :=
  m.take 1 = [ι ch.1] ∧ m.length = ch.2

/-! ## Integer counts -/

section Counts

variable {K α : Type*}

open Classical

/-- A list with no item of message `m` has net count zero for `m`. -/
theorem netBy_eq_zero_of_forall_ne {R : List (ℤ × α)} {m : α} (h : ∀ x ∈ R, x.2 ≠ m) :
    netBy id R m = 0 := by
  induction R with
  | nil => simp [netBy]
  | cons x R ih =>
    rw [netBy_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [h x List.mem_cons_self]

/-- In a list balanced over the integers, the net count of a message in the first part is minus
its net count in the second. -/
theorem netBy_left_eq_neg {S R : List (ℤ × α)} (hbal : IntBalancedBy id (S ++ R)) (m : α) :
    netBy id S m = -netBy id R m := by
  have h : netBy id (S ++ R) m = 0 := hbal m
  rw [netBy_append] at h
  omega

/-- The net count of a message among the items whose message satisfies `P`: its net count if it
satisfies `P`, zero otherwise. -/
theorem netBy_filter (P : α → Prop) (S : List (ℤ × α)) (m : α) :
    netBy id (S.filter fun it => decide (P it.2)) m = if P m then netBy id S m else 0 := by
  induction S with
  | nil => simp [netBy]
  | cons x S ih =>
    by_cases hx : P x.2
    · rw [List.filter_cons, ite_eq_left_of_eq_true _ _ (by simpa using hx), netBy_cons, netBy_cons, ih]
      by_cases hxm : x.2 = m
      · subst hxm
        simp [hx]
      · simp [hxm]
    · rw [List.filter_cons, ite_eq_right_of_eq_false _ _ (by simpa using hx), ih, netBy_cons]
      by_cases hxm : x.2 = m
      · subst hxm
        simp [hx]
      · simp [hxm]

/-- The messages sent by the items whose message satisfies `P` are the messages sent that
satisfy `P`. -/
theorem sentMsgs_filter (P : α → Prop) (S : List (ℤ × α)) :
    sentMsgs (S.filter fun it => decide (P it.2)) = (sentMsgs S).filter P := by
  unfold sentMsgs
  rw [Multiset.filter_coe]
  congr 1
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [List.filter_cons, List.flatMap_cons, List.filter_append, ← ih]
    by_cases hx : P x.2
    · simp [hx]
    · simp [hx]

/-- The messages received by the items whose message satisfies `P` are the messages received
that satisfy `P`. -/
theorem receivedMsgs_filter (P : α → Prop) (S : List (ℤ × α)) :
    receivedMsgs (S.filter fun it => decide (P it.2)) = (receivedMsgs S).filter P := by
  unfold receivedMsgs
  rw [Multiset.filter_coe]
  congr 1
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [List.filter_cons, List.flatMap_cons, List.filter_append, ← ih]
    by_cases hx : P x.2
    · simp [hx]
    · simp [hx]

end Counts

/-! ## The meaning of integer balance for tagged items -/

section Meaning

variable {K α : Type*}

open Classical

/-- **A message with a nonzero net count among the senders is received.** If `R` carries the
messages of the receivers of `items` and `S ++ R` is balanced over the integers, every message
with a nonzero net count in `S` is the message of a receiver of `items`. Only membership: the
integers of the receivers are free, and the count is compared with nothing. -/
theorem mem_receivers_of_netBy_ne_zero {items : List (Bool × K × α)} {S R : List (ℤ × α)}
    (hR : R.map Prod.snd = (receiversOf items).map Prod.snd) (hbal : IntBalancedBy id (S ++ R))
    {m : α} (hm : netBy id S m ≠ 0) : m ∈ (receiversOf items).map Prod.snd := by
  rw [← hR]
  by_contra hmR
  refine hm ?_
  rw [netBy_left_eq_neg hbal, netBy_eq_zero_of_forall_ne fun x hx he =>
    hmR (List.mem_map.mpr ⟨x, hx, he⟩), neg_zero]

/-- **Messages no receiver carries are counted exactly.** If `R` carries the messages of the
receivers of `items`, `S ++ R` is balanced over the integers, and no receiver of `items` has a
message satisfying `P`, then: no item of `R` has a message satisfying `P`; every message
satisfying `P` has net count zero in `S`; the items of `S` with a message satisfying `P` are
balanced over the integers; and the messages satisfying `P` that `S` sends are, as a multiset,
those it receives. -/
theorem senderOnly_of_intBalanced {items : List (Bool × K × α)} {S R : List (ℤ × α)}
    (hR : R.map Prod.snd = (receiversOf items).map Prod.snd) (hbal : IntBalancedBy id (S ++ R))
    (P : α → Prop) (hP : ∀ x ∈ receiversOf items, ¬ P x.2) :
    (∀ x ∈ R, ¬ P x.2) ∧ (∀ m, P m → netBy id S m = 0) ∧
      IntBalancedBy id (S.filter fun it => decide (P it.2)) ∧
      sentMsgs (S.filter fun it => decide (P it.2)) =
        receivedMsgs (S.filter fun it => decide (P it.2)) ∧
      (sentMsgs S).filter P = (receivedMsgs S).filter P := by
  have hRP : ∀ x ∈ R, ¬ P x.2 := by
    intro x hx hPx
    have hmem : x.2 ∈ (receiversOf items).map Prod.snd := hR ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
    exact hP y hy (hyx ▸ hPx)
  have hS : ∀ m, P m → netBy id S m = 0 := by
    intro m hm
    rw [netBy_left_eq_neg hbal, netBy_eq_zero_of_forall_ne fun x hx he => hRP x hx (he ▸ hm),
      neg_zero]
  have hbalP : IntBalancedBy id (S.filter fun it => decide (P it.2)) := by
    intro m
    change netBy id _ m = 0
    rw [netBy_filter]
    split
    · next hm => exact hS m hm
    · rfl
  have hsent := sent_eq_received hbalP
  refine ⟨hRP, hS, hbalP, hsent, ?_⟩
  rw [← sentMsgs_filter, ← receivedMsgs_filter]
  exact hsent

end Meaning

end Cryptix.CertiFRI.Stark.Model

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Polynomial

variable {F EF D K : Type}

/-! ## The executable classification -/

section Classification

variable [FieldOps F]

/-- **`lookupIsTable` is `keyRecv`**: the executable classification of the lookups of a key is
the classification of the integer balance theorems. -/
theorem keyRecv_eq_lookupIsTable (sys : System F D) : keyRecv sys = lookupIsTable sys := by
  funext c l
  unfold keyRecv checkedRecv lookupRecv senderOk lookupIsTable
  cases (sweepWeight unitWeight (boolZeroCols (· == 1) c.graph) c.graph.nodes).getD
      l.multiplicity none <;> rfl

omit [FieldOps F] in
/-- A circuit of a system read by position is a circuit of the system or the default circuit. -/
theorem circuits_getD_mem_or_default (sys : System F D) (i : ℕ) :
    sys.circuits.getD i default ∈ sys.circuits ∨ sys.circuits.getD i default = default := by
  rw [Array.getD_eq_getD_getElem?]
  cases hi : sys.circuits[i]? with
  | none => exact Or.inr rfl
  | some c => exact Or.inl (Array.mem_of_getElem? hi)

omit [FieldOps F] in
/-- The default circuit has no lookup. -/
theorem lookups_default_circuit : (default : Circuit F).graph.lookups.toList = [] := by
  with_unfolding_all rfl

end Classification

/-! ## The receivers of a batch -/

section Receivers

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] in
/-- **A receiver of a batch is a row of a table.** A receiver among the lookup messages of a
batch for a selection is sent by a lookup `l` that `recv` classifies as a receiver, of the
circuit of an active pair `p` of a shard `e`, on a row `r` below the trace height of the pair:
its message is the arguments of `l` evaluated on that row of the selected tuple. -/
theorem mem_receiversOf_batchItemsJT {recv : Circuit F → Lookup → Bool}
    {pre : BatchPreamble F D} {sel : Selection (K := K) sys} {x : K × List K}
    (hx : x ∈ receiversOf (batchItemsJT M sys recv pre sel)) :
    ∃ e ∈ pre.headers.toList.zipIdx, ∃ p ∈ (activeIndices e.1.active).zipIdx,
      ∃ r < 2 ^ e.1.logDegrees.getD p.2 0,
      ∃ l ∈ (sys.circuits.getD p.1 default).graph.lookups.toList,
        recv (sys.circuits.getD p.1 default) l = true ∧
        x.2 = l.args.toList.map fun a =>
          (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
            (colsPlainRow M sys e.1.logDegrees p
              (colsOfTuple (sys.circuits.getD p.1 default) 0 (sel e.2 p)) r)).getD a 0 := by
  rcases x with ⟨x1, x2⟩
  rw [mem_receiversOf] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, -, hc⟩ := List.mem_map.mp hx
      simp at hc
    · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
      unfold circuitMsgsT at hx
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨l, hl, hlx⟩ := List.mem_map.mp hx
      simp only [Prod.mk.injEq] at hlx
      exact ⟨e, he, p, hp, r, List.mem_range.mp hr, l, hl, hlx.1, hlx.2.2.symm⟩
  · obtain ⟨m, -, hm⟩ := List.mem_map.mp hx
    simp at hm

omit [DecidableEq K] in
/-- **The receivers of a batch are on table channels.** For a key whose circuits pass the arity
check of some channels (as `balanceKeyOk` gives), a receiver of `keyRecv` among the lookup
messages of a batch, for any selection, is not on a channel on which no table receiver of the
key sends. -/
theorem not_onChan_of_mem_receiversOf {chans : List (F × ℕ)}
    (hsys : sys.circuits.all (circuitArityOk chans) = true) {ch : F × ℕ}
    (hch : chanHasReceiver sys ch = false) {pre : BatchPreamble F D}
    (sel : Selection (K := K) sys) {x : K × List K}
    (hx : x ∈ receiversOf (batchItemsJT M sys (keyRecv sys) pre sel)) :
    ¬ OnChan M.base.toModel ch x.2 := by
  obtain ⟨e, -, p, -, r, -, l, hl, hrecv, hx2⟩ := mem_receiversOf_batchItemsJT hx
  rintro ⟨htake, hlen⟩
  rcases circuits_getD_mem_or_default sys p.1 with hc | hc
  swap
  · rw [hc, lookups_default_circuit] at hl
    cases hl
  have hcirc := Array.all_eq_true_iff_forall_mem.mp hsys _ hc
  unfold circuitArityOk at hcirc
  have hla := Array.all_eq_true_iff_forall_mem.mp hcirc l (Array.mem_toList_iff.mp hl)
  unfold lookupArityOk at hla
  split at hla
  · next a ha =>
    split at hla
    · next t hnode =>
      have hlc : lookupChan (sys.circuits.getD p.1 default).graph.nodes l =
          some (t, l.args.size) := by
        unfold lookupChan
        rw [ha]
        simp only [hnode]
      have htag : x.2.take 1 = [M.base.toModel t] := by
        rw [hx2]
        rcases hargs : l.args with ⟨_ | ⟨a', as⟩⟩
        · rw [hargs] at ha
          cases ha
        · rw [hargs] at ha
          simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          simpa [Array.getD_eq_getD_getElem?] using getD_sweep_const M.base.toModel _ _ hnode
      have hsize : x.2.length = l.args.size := by
        rw [hx2, List.length_map, Array.length_toList]
      have hι : M.base.toModel t = M.base.toModel ch.1 := by
        rw [htag] at htake
        exact List.head_eq_of_cons_eq htake
      have hrec : chanHasReceiver sys ch = true := by
        unfold chanHasReceiver
        refine Array.any_eq_true'.mpr ⟨_, hc, Array.any_eq_true'.mpr
          ⟨l, Array.mem_toList_iff.mp hl, ?_⟩⟩
        rw [← keyRecv_eq_lookupIsTable, hrecv, hlc, Bool.true_and]
        simp only [chanMatch, Bool.and_eq_true, beq_iff_eq]
        exact ⟨(M.base.beq_iff _ _).mpr hι, hsize.symm.trans hlen⟩
      rw [hrec] at hch
      cases hch
    · cases hla
  · cases hla

end Receivers

/-! ## The meaning of the lookup conjunct -/

section Main

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  {M : StarkModel F EF K} {sys : System F D}

open Classical

omit [DecidableEq K] in
/-- **The meaning of integer lookup balance of a batch**, for any selection of tuples. Let `S`
and `R` be integers for the senders and the table receivers of `keyRecv` among the lookup
messages of a batch, `R` carrying the messages of the receivers, with `S ++ R` balanced over the
integers, for a key whose circuits pass the arity check of some channels. Then:

* every message with a nonzero net count in `S` is the message of a table receiver of the batch:
  a lookup `l` classified as a receiver, of the circuit of an active pair `p` of a shard `e`, on
  a row `r` of the pair (`mem_receiversOf_batchItemsJT`);
* for every channel `ch` on which no table receiver of the key sends (`senderOnlyChan`): no item
  of `R` is on `ch`, every message on `ch` has net count zero in `S`, the items of `S` on `ch`
  are balanced over the integers, and the messages on `ch` that `S` sends are, as a multiset,
  the messages on `ch` it receives.

`S` contains the claims and the batch messages: those on a sender-only channel are counted
exactly against the lookups on that channel. On a table channel only membership holds. -/
theorem lookupMeaning_batchItemsJT {chans : List (F × ℕ)}
    (hsys : sys.circuits.all (circuitArityOk chans) = true) {pre : BatchPreamble F D}
    (sel : Selection (K := K) sys) {S R : List (ℤ × List K)}
    (hR : R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre sel)).map Prod.snd)
    (hbal : IntBalancedBy id (S ++ R)) :
    (∀ m, netBy id S m ≠ 0 →
      ∃ e ∈ pre.headers.toList.zipIdx, ∃ p ∈ (activeIndices e.1.active).zipIdx,
        ∃ r < 2 ^ e.1.logDegrees.getD p.2 0,
        ∃ l ∈ (sys.circuits.getD p.1 default).graph.lookups.toList,
          keyRecv sys (sys.circuits.getD p.1 default) l = true ∧
          m = l.args.toList.map fun a =>
            (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
              (colsPlainRow M sys e.1.logDegrees p
                (colsOfTuple (sys.circuits.getD p.1 default) 0 (sel e.2 p)) r)).getD a 0) ∧
    ∀ ch : F × ℕ, senderOnlyChan sys ch = true →
      (∀ x ∈ R, ¬ OnChan M.base.toModel ch x.2) ∧
      (∀ m, OnChan M.base.toModel ch m → netBy id S m = 0) ∧
      IntBalancedBy id (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
      sentMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) =
        receivedMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
      (sentMsgs S).filter (OnChan M.base.toModel ch) =
        (receivedMsgs S).filter (OnChan M.base.toModel ch) := by
  refine ⟨fun m hm => ?_, fun ch hch => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_receivers_of_netBy_ne_zero hR hbal hm)
    exact mem_receiversOf_batchItemsJT hx
  · have hch' : chanHasReceiver sys ch = false := by
      unfold senderOnlyChan at hch
      simpa using hch
    exact senderOnly_of_intBalanced hR hbal _ fun x hx =>
      not_onChan_of_mem_receiversOf hsys hch' sel hx

/-- **The meaning of the lookup conjunct of a batch statement**, for any selection of tuples:
from the integers `S` and `R` of the conjunct of `BatchStatementHolds`, stated for the
selection `sel`, `lookupMeaning_batchItemsJT`. The key passes `balanceKeyOk`. -/
theorem lookupMeaning_of_conjunct {char : ℕ} {B : BatchBounds} (hkey : balanceKeyOk char B sys = true)
    {pre : BatchPreamble F D} (sel : Selection (K := K) sys)
    (h : ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre sel) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre sel)).map Prod.snd ∧
      (∀ m, ((netBy id R m : ℤ) : K) =
        (((receiversOf (batchItemsJT M sys (keyRecv sys) pre sel)).filter
          fun t => t.2 = m).map Prod.fst).sum) ∧
      ((S ++ R).map Prod.snd).Perm ((batchItemsJ M sys pre sel).map Prod.snd) ∧
      IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)) :
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre sel) ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre sel)).map Prod.snd ∧
      (∀ m, netBy id S m ≠ 0 →
        ∃ e ∈ pre.headers.toList.zipIdx, ∃ p ∈ (activeIndices e.1.active).zipIdx,
          ∃ r < 2 ^ e.1.logDegrees.getD p.2 0,
          ∃ l ∈ (sys.circuits.getD p.1 default).graph.lookups.toList,
            keyRecv sys (sys.circuits.getD p.1 default) l = true ∧
            m = l.args.toList.map fun a =>
              (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
                (colsPlainRow M sys e.1.logDegrees p
                  (colsOfTuple (sys.circuits.getD p.1 default) 0 (sel e.2 p)) r)).getD a 0) ∧
      ∀ ch : F × ℕ, senderOnlyChan sys ch = true →
        (∀ x ∈ R, ¬ OnChan M.base.toModel ch x.2) ∧
        (∀ m, OnChan M.base.toModel ch m → netBy id S m = 0) ∧
        IntBalancedBy id (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
        sentMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) =
          receivedMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
        (sentMsgs S).filter (OnChan M.base.toModel ch) =
          (receivedMsgs S).filter (OnChan M.base.toModel ch) := by
  obtain ⟨S, R, hS, -, hR, -, -, hbal, -⟩ := h
  rw [balanceKeyOk, Bool.and_eq_true, systemArityOk, Bool.and_eq_true] at hkey
  exact ⟨S, R, hS, hR, lookupMeaning_batchItemsJT hkey.1.2 sel hR hbal⟩

end Main

/-! ## From the batch statement -/

section Statement

variable [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

open Classical

/-- **The meaning of the lookup conclusion of `BatchStatementHolds`.** For a key that passes
`balanceKeyOk`, the tuples `w` of the statement and its integers `S`, `R` satisfy
`lookupMeaning_batchItemsJT` for the stage-1 projections of `w`: a message with a nonzero net
count in `S` is the message of a row of a table receiver; on a channel with no table receiver
the messages are counted exactly. -/
theorem BatchStatementHolds.lookupMeaning {char : ℕ} {B : BatchBounds} {pre : BatchPreamble F D}
    (h : BatchStatementHolds M sys T B pre) (hkey : balanceKeyOk char B sys = true) :
    ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).map Prod.snd ∧
      (∀ m, netBy id S m ≠ 0 →
        ∃ e ∈ pre.headers.toList.zipIdx, ∃ p ∈ (activeIndices e.1.active).zipIdx,
          ∃ r < 2 ^ e.1.logDegrees.getD p.2 0,
          ∃ l ∈ (sys.circuits.getD p.1 default).graph.lookups.toList,
            keyRecv sys (sys.circuits.getD p.1 default) l = true ∧
            m = l.args.toList.map fun a =>
              (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
                (colsPlainRow M sys e.1.logDegrees p
                  (colsOfTuple (sys.circuits.getD p.1 default) 0
                    (projTuple1 _ (w e.2 p))) r)).getD a 0) ∧
      ∀ ch : F × ℕ, senderOnlyChan sys ch = true →
        (∀ x ∈ R, ¬ OnChan M.base.toModel ch x.2) ∧
        (∀ m, OnChan M.base.toModel ch m → netBy id S m = 0) ∧
        IntBalancedBy id (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
        sentMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) =
          receivedMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
        (sentMsgs S).filter (OnChan M.base.toModel ch) =
          (receivedMsgs S).filter (OnChan M.base.toModel ch) := by
  obtain ⟨w, -, -, -, hlk⟩ := h
  exact ⟨w, lookupMeaning_of_conjunct hkey _ hlk⟩

/-- **The meaning of the lookup conclusion of `BatchStatementHoldsPlain`**, whose lookups read
the stage-1 tuples `w` directly: `lookupMeaning_batchItemsJT` for the selection `w`. -/
theorem BatchStatementHoldsPlain.lookupMeaning {char : ℕ} {B : BatchBounds}
    {pre : BatchPreamble F D} (h : BatchStatementHoldsPlain M sys T B pre)
    (hkey : balanceKeyOk char B sys = true) :
    ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w1 (sys.circuits.getD p.1 default)) → K[X],
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) = sendersOf (batchItemsJT M sys (keyRecv sys) pre w) ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre w)).map Prod.snd ∧
      (∀ m, netBy id S m ≠ 0 →
        ∃ e ∈ pre.headers.toList.zipIdx, ∃ p ∈ (activeIndices e.1.active).zipIdx,
          ∃ r < 2 ^ e.1.logDegrees.getD p.2 0,
          ∃ l ∈ (sys.circuits.getD p.1 default).graph.lookups.toList,
            keyRecv sys (sys.circuits.getD p.1 default) l = true ∧
            m = l.args.toList.map fun a =>
              (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
                (colsPlainRow M sys e.1.logDegrees p
                  (colsOfTuple (sys.circuits.getD p.1 default) 0 (w e.2 p)) r)).getD a 0) ∧
      ∀ ch : F × ℕ, senderOnlyChan sys ch = true →
        (∀ x ∈ R, ¬ OnChan M.base.toModel ch x.2) ∧
        (∀ m, OnChan M.base.toModel ch m → netBy id S m = 0) ∧
        IntBalancedBy id (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
        sentMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) =
          receivedMsgs (S.filter fun it => decide (OnChan M.base.toModel ch it.2)) ∧
        (sentMsgs S).filter (OnChan M.base.toModel ch) =
          (receivedMsgs S).filter (OnChan M.base.toModel ch) := by
  obtain ⟨w, -, -, -, hlk⟩ := h
  exact ⟨w, lookupMeaning_of_conjunct hkey _ hlk⟩

end Statement

end Cryptix.CertiFRI.Exec.Stark
