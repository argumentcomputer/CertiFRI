import CryptixProofs.CertiFRI.Theory.Stark.BalanceWeight

/-!
# Balance with table receivers

A lookup system sends messages of two kinds:

* *senders*, whose multiplicities are images of small integers (a constant
  `±1`, a boolean column, or a sum of such), so that they have an integer
  lift (`IntLift`, `BalanceWeight.lean`);
* *table receivers*, whose multiplicity is a column the prover fills freely
  and whose message on each row is an entry of a table. Nothing bounds such a
  multiplicity: it is any element of the field.

`intBalancedBy_of_fieldBalancedBy` does not apply to such a system, because
the receivers have no small integer lift. This file proves what balance in the
field does give.

## The statement

Let `S` be the integer lifts of the senders, whose absolute values add up to
less than the characteristic `p`, and `T` the receivers, with multiplicities in
the field. Write `netBy key S b` for the net integer multiplicity with which
the senders send messages of key `b`. If `S` (cast to the field) followed by
`T` is balanced by `key` in the field, then (`TableBalanceBy`):

* **membership**: every key with a nonzero net sender multiplicity is the key
  of some receiver's message;
* **counting**: for every key, the multiplicities of the receivers with that
  key add up to minus the image of the net sender multiplicity.

Only the sum over receivers with one key is determined. When the keys of the
receivers' messages are pairwise distinct (each table entry occurs on one row),
that sum has one term: the multiplicity of each receiver is the image of minus
the net count of the sender uses of its entry
(`TableBalanceBy.eq_neg_netBy_of_nodup`), and the senders followed by the
receivers with these integer multiplicities are balanced over the integers
(`TableBalanceBy.intBalancedBy_of_nodup`). When an entry occurs on several
rows, the individual multiplicities are not determined, and need not be
images of integers: only their sum is. That is the counting statement, and no
more holds.

## Contents

* `netBy`, `natAbs_netBy_le`, `cast_netBy`: the net integer multiplicity of a
  key and its bound.
* `TableBalanceBy key S T`: membership and counting.
  `tableBalanceBy_of_fieldBalancedBy`: they follow from balance in the field
  when the absolute values of the sender multiplicities add up to less than
  `p`.
* `TableBalanceBy.eq_neg_netBy_of_nodup`, `recvLift`, `map_recvLift`,
  `TableBalanceBy.intBalancedBy_of_nodup`: the distinct-entry case.
* `TableBalanceBy.id_of_injOn`: when the key is injective on the messages,
  the statement holds message by message.
  `TableBalanceBy.sent_eq_received_of_nodup`: then, for distinct table
  messages, the multisets of messages sent and received are equal.
* `sendersOf`, `receiversOf`: the two parts of a list of items tagged with
  their role. `fieldBalancedBy_senders_append_receivers`,
  `perm_senders_append_receivers`: balance does not see the order.
* `exists_tableBalanceBy`, `exists_tableBalance_of_hasArity`: the statement
  for a tagged list balanced in the field, by key and, for messages whose
  first `k` arguments fix their length, by message.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial

/-! ## Net multiplicities -/

section Net

variable {α β : Type*}

open Classical

/-- The net integer multiplicity with which the items of `zs` send messages of
key `b`: the sum of the multiplicities of the items whose message has key
`b`. -/
noncomputable def netBy (key : α → β) (zs : List (ℤ × α)) (b : β) : ℤ :=
  ((zs.filter fun it => key it.2 = b).map Prod.fst).sum

/-- The net multiplicity of a key is at most the sum of the absolute values of
all the multiplicities. -/
theorem natAbs_netBy_le (key : α → β) (zs : List (ℤ × α)) (b : β) :
    (netBy key zs b).natAbs ≤ (zs.map fun it => it.1.natAbs).sum := by
  classical
  induction zs with
  | nil => simp [netBy]
  | cons z zs ih =>
    unfold netBy at ih ⊢
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rw [List.map_cons, List.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    · exact ih.trans (Nat.le_add_left _ _)

/-- `IntBalancedBy` is the vanishing of every net multiplicity. -/
theorem intBalancedBy_iff_netBy (key : α → β) (zs : List (ℤ × α)) :
    IntBalancedBy key zs ↔ ∀ b, netBy key zs b = 0 :=
  Iff.rfl

/-- The net multiplicity of a concatenation. -/
theorem netBy_append (key : α → β) (zs zs' : List (ℤ × α)) (b : β) :
    netBy key (zs ++ zs') b = netBy key zs b + netBy key zs' b := by
  unfold netBy
  rw [List.filter_append, List.map_append, List.sum_append]

/-- The sum of the multiplicities, in a ring, of the images of integer items
with a key is the image of their net multiplicity. -/
theorem cast_netBy {K : Type*} [Ring K] (key : α → β) (zs : List (ℤ × α)) (b : β) :
    ((((zs.map fun it => ((it.1 : K), it.2)).filter fun it => key it.2 = b).map
      Prod.fst).sum) = ((netBy key zs b : ℤ) : K) := by
  classical
  unfold netBy
  rw [List.filter_map, List.map_map, Int.cast_list_sum, List.map_map]
  rfl

/-- An integer that is zero in a field of characteristic `p`, and whose
absolute value is below `p`, is zero. -/
theorem eq_zero_of_intCast_eq_zero_of_natAbs_lt {K : Type*} [Field K] {p : ℕ} [CharP K p] {n : ℤ}
    (h : (n : K) = 0) (hp : p = 0 ∨ n.natAbs < p) : n = 0 := by
  rw [CharP.intCast_eq_zero_iff K p] at h
  rcases hp with rfl | hp
  · rw [Nat.cast_zero] at h
    exact zero_dvd_iff.mp h
  · refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ?_
    rw [Int.natAbs_natCast]
    exact hp

end Net

/-! ## Membership and counting -/

section Table

variable {K α β : Type*}

open Classical

/-- **Table balance by a key.** For the senders `S`, with integer
multiplicities, and the receivers `T`, with multiplicities in a ring:

* `mem`: every key with a nonzero net sender multiplicity is the key of the
  message of some receiver;
* `sum`: for every key, the multiplicities of the receivers whose message has
  that key add up to minus the image of the net sender multiplicity. -/
structure TableBalanceBy [Ring K] (key : α → β) (S : List (ℤ × α)) (T : List (K × α)) :
    Prop where
  /-- A key the senders use with a nonzero net multiplicity is in the table. -/
  mem : ∀ b, netBy key S b ≠ 0 → ∃ t ∈ T, key t.2 = b
  /-- The receivers with one key take minus the net sender multiplicity. -/
  sum : ∀ b, ((T.filter fun t => key t.2 = b).map Prod.fst).sum = -((netBy key S b : ℤ) : K)

/-- **Membership and counting from balance in the field.** If the senders `S`,
cast to a field of characteristic `p`, followed by the receivers `T`, are
balanced by `key` in the field, and the absolute values of the sender
multiplicities add up to less than `p`, then every key the senders use with a
nonzero net multiplicity is the key of a receiver's message, and the
receivers with one key have multiplicities adding up to minus the image of the
net sender multiplicity. No hypothesis is made on the multiplicities of the
receivers. -/
theorem tableBalanceBy_of_fieldBalancedBy [Field K] {p : ℕ} [CharP K p] (key : α → β)
    {S : List (ℤ × α)} {T : List (K × α)}
    (hbal : FieldBalancedBy key (S.map (fun it => ((it.1 : K), it.2)) ++ T))
    (hsmall : p = 0 ∨ (S.map fun it => it.1.natAbs).sum < p) : TableBalanceBy key S T := by
  classical
  have hsum : ∀ b, ((T.filter fun t => key t.2 = b).map Prod.fst).sum =
      -((netBy key S b : ℤ) : K) := by
    intro b
    have h := hbal b
    rw [List.filter_append, List.map_append, List.sum_append, cast_netBy] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨fun b hb => ?_, hsum⟩
  by_contra hT
  refine hb (eq_zero_of_intCast_eq_zero_of_natAbs_lt (K := K) (p := p) ?_
    (hsmall.imp_right fun h => lt_of_le_of_lt (natAbs_netBy_le key S b) h))
  have h := hsum b
  rw [List.filter_eq_nil_iff.mpr fun t ht hk => hT ⟨t, ht, of_decide_eq_true hk⟩,
    List.map_nil, List.sum_nil] at h
  exact neg_eq_zero.mp h.symm

/-- In a list whose keys are pairwise distinct, the members with the key of a
member are that member alone. -/
theorem filter_key_eq_singleton {γ : Type*} (f : γ → β) {l : List γ}
    (hnodup : (l.map f).Nodup) {x : γ} (hx : x ∈ l) : l.filter (fun y => f y = f x) = [x] := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ite_eq_left (decide_eq_true rfl), List.filter_eq_nil_iff.mpr]
      intro y hy hfy
      exact hnodup.1 (List.mem_map.mpr ⟨y, hy, of_decide_eq_true hfy⟩)
    · have hne : f a ≠ f x := fun h => hnodup.1 (h ▸ List.mem_map_of_mem hx)
      rw [ite_eq_right (by simpa using hne)]
      exact ih hnodup.2 hx

/-- **The distinct-entry case.** If the messages of the receivers have
pairwise distinct keys, the multiplicity of each receiver is the image of
minus the net sender multiplicity of its key. -/
theorem TableBalanceBy.eq_neg_netBy_of_nodup [Ring K] {key : α → β} {S : List (ℤ × α)}
    {T : List (K × α)} (h : TableBalanceBy key S T) (hnodup : (T.map fun t => key t.2).Nodup)
    {t : K × α} (ht : t ∈ T) : t.1 = -((netBy key S (key t.2) : ℤ) : K) := by
  classical
  have hs := h.sum (key t.2)
  rw [filter_key_eq_singleton (fun t : K × α => key t.2) hnodup ht,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  exact hs

/-- The receivers with integer multiplicities: each takes minus the net sender
multiplicity of the key of its message. -/
noncomputable def recvLift [Ring K] (key : α → β) (S : List (ℤ × α)) (T : List (K × α)) :
    List (ℤ × α) :=
  T.map fun t => (-netBy key S (key t.2), t.2)

/-- For receivers with pairwise distinct keys, `recvLift` is an integer lift of
their multiplicities. -/
theorem TableBalanceBy.map_recvLift [Ring K] {key : α → β} {S : List (ℤ × α)}
    {T : List (K × α)} (h : TableBalanceBy key S T) (hnodup : (T.map fun t => key t.2).Nodup) :
    (recvLift key S T).map (fun it => ((it.1 : K), it.2)) = T := by
  rw [recvLift, List.map_map]
  conv_rhs => rw [← List.map_id T]
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply, Int.cast_neg, id]
  rw [← h.eq_neg_netBy_of_nodup hnodup ht]

/-- **Integer balance for distinct table entries.** If the messages of the
receivers have pairwise distinct keys, the senders followed by `recvLift` are
balanced by `key` over the integers. -/
theorem TableBalanceBy.intBalancedBy_of_nodup [Ring K] {key : α → β} {S : List (ℤ × α)}
    {T : List (K × α)} (h : TableBalanceBy key S T) (hnodup : (T.map fun t => key t.2).Nodup) :
    IntBalancedBy key (S ++ recvLift key S T) := by
  classical
  intro b
  change netBy key (S ++ recvLift key S T) b = 0
  rw [netBy_append]
  by_cases hb : ∃ t ∈ T, key t.2 = b
  · obtain ⟨t, ht, rfl⟩ := hb
    have hf : (recvLift key S T).filter (fun it => decide (key it.2 = key t.2)) =
        [(-netBy key S (key t.2), t.2)] := by
      rw [recvLift, List.filter_map]
      have hT := filter_key_eq_singleton (fun t : K × α => key t.2) hnodup ht
      have hc : (T.filter ((fun it : ℤ × α => decide (key it.2 = key t.2)) ∘
          fun t => (-netBy key S (key t.2), t.2))) =
          T.filter (fun y : K × α => decide (key y.2 = key t.2)) := rfl
      rw [hc, hT, List.map_cons, List.map_nil]
    have hn : netBy key (recvLift key S T) (key t.2) = -netBy key S (key t.2) := by
      conv_lhs => rw [netBy, hf]
      simp
    rw [hn, add_neg_cancel]
  · have hS : netBy key S b = 0 := by
      by_contra hS
      exact hb (h.mem b hS)
    have hR : netBy key (recvLift key S T) b = 0 := by
      unfold netBy
      rw [List.filter_eq_nil_iff.mpr, List.map_nil, List.sum_nil]
      intro it hit hk
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hit
      exact hb ⟨t, ht, of_decide_eq_true hk⟩
    rw [hS, hR, add_zero]

/-- On a set where the key is injective, filtering by the key of a member is
filtering by the member. -/
private theorem filter_key_eq_filter_id {γ : Type*} {key : α → β} {A : Set α}
    (hinj : Set.InjOn key A) (l : List (γ × α)) (hl : ∀ x ∈ l, x.2 ∈ A) {m : α} (hm : m ∈ A) :
    l.filter (fun x => decide (key x.2 = key m)) = l.filter (fun x => decide (id x.2 = m)) := by
  refine List.filter_congr fun x hx => ?_
  simp only [id, decide_eq_decide]
  exact ⟨fun hk => hinj (hl x hx) hm hk, fun he => he ▸ rfl⟩

/-- No member of a list with messages in `A` has a message outside `A`. -/
private theorem filter_id_eq_nil {γ : Type*} {A : Set α} (l : List (γ × α))
    (hl : ∀ x ∈ l, x.2 ∈ A) {m : α} (hm : m ∉ A) :
    l.filter (fun x => decide (id x.2 = m)) = [] := by
  refine List.filter_eq_nil_iff.mpr fun x hx he => hm ?_
  rw [← of_decide_eq_true he]
  exact hl x hx

/-- **Table balance message by message.** When the key is injective on a set
holding the messages of the senders and of the receivers, table balance by the
key is table balance by message. -/
theorem TableBalanceBy.id_of_injOn [Ring K] {key : α → β} {S : List (ℤ × α)}
    {T : List (K × α)} (h : TableBalanceBy key S T) {A : Set α} (hS : ∀ s ∈ S, s.2 ∈ A)
    (hT : ∀ t ∈ T, t.2 ∈ A) (hinj : Set.InjOn key A) : TableBalanceBy id S T := by
  have hnet : ∀ m, netBy id S m = if m ∈ A then netBy key S (key m) else 0 := by
    intro m
    split
    · next hm =>
      unfold netBy
      rw [← filter_key_eq_filter_id hinj S hS hm]
    · next hm =>
      unfold netBy
      rw [filter_id_eq_nil S hS hm]
      rfl
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · rw [hnet] at hm
    split at hm
    · next hA =>
      obtain ⟨t, ht, hk⟩ := h.mem _ hm
      exact ⟨t, ht, hinj (hT t ht) hA hk⟩
    · exact absurd rfl hm
  · rw [hnet]
    split
    · next hA =>
      rw [← h.sum (key m), filter_key_eq_filter_id hinj T hT hA]
    · next hA =>
      rw [filter_id_eq_nil T hT hA]
      simp

/-- **Messages sent are the messages received, for distinct table messages.**
If the messages of the receivers are pairwise distinct, the senders followed by
`recvLift` are an integer lift of the senders followed by the receivers that is
balanced message by message: the multiset of the messages sent is that of the
messages received. -/
theorem TableBalanceBy.sent_eq_received_of_nodup [Ring K] {S : List (ℤ × α)}
    {T : List (K × α)} (h : TableBalanceBy id S T) (hnodup : (T.map Prod.snd).Nodup) :
    (S ++ recvLift id S T).map (fun it => ((it.1 : K), it.2)) =
        S.map (fun it => ((it.1 : K), it.2)) ++ T ∧
      IntBalancedBy id (S ++ recvLift id S T) ∧
      sentMsgs (S ++ recvLift id S T) = receivedMsgs (S ++ recvLift id S T) := by
  have hnodup' : (T.map fun t => id t.2).Nodup := hnodup
  have hbal := h.intBalancedBy_of_nodup hnodup'
  exact ⟨by rw [List.map_append, h.map_recvLift hnodup'], hbal, sent_eq_received hbal⟩

end Table

/-! ## Tagged items -/

section Tagged

variable {K α β : Type*}

/-- The senders of a list of items tagged with their role: the items tagged
`false`. -/
def sendersOf (tl : List (Bool × K × α)) : List (K × α) :=
  (tl.filter fun it => !it.1).map Prod.snd

/-- The receivers of a list of items tagged with their role: the items tagged
`true`. -/
def receiversOf (tl : List (Bool × K × α)) : List (K × α) :=
  (tl.filter fun it => it.1).map Prod.snd

@[simp] theorem sendersOf_nil : sendersOf ([] : List (Bool × K × α)) = [] := rfl

@[simp] theorem receiversOf_nil : receiversOf ([] : List (Bool × K × α)) = [] := rfl

theorem sendersOf_append (l₁ l₂ : List (Bool × K × α)) :
    sendersOf (l₁ ++ l₂) = sendersOf l₁ ++ sendersOf l₂ := by
  simp [sendersOf, List.filter_append]

theorem receiversOf_append (l₁ l₂ : List (Bool × K × α)) :
    receiversOf (l₁ ++ l₂) = receiversOf l₁ ++ receiversOf l₂ := by
  simp [receiversOf, List.filter_append]

theorem sendersOf_flatMap {ι : Type*} (l : List ι) (f : ι → List (Bool × K × α)) :
    sendersOf (l.flatMap f) = l.flatMap fun i => sendersOf (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, sendersOf_append, ih, List.flatMap_cons]

theorem receiversOf_flatMap {ι : Type*} (l : List ι) (f : ι → List (Bool × K × α)) :
    receiversOf (l.flatMap f) = l.flatMap fun i => receiversOf (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, receiversOf_append, ih, List.flatMap_cons]

/-- Items all tagged as senders are their own senders. -/
theorem sendersOf_map_false {ι : Type*} (l : List ι) (f : ι → K × α) :
    sendersOf (l.map fun i => (false, f i)) = l.map f := by
  simp [sendersOf, List.filter_map, Function.comp_def]

/-- Items all tagged as senders have no receivers. -/
theorem receiversOf_map_false {ι : Type*} (l : List ι) (f : ι → K × α) :
    receiversOf (l.map fun i => (false, f i)) = [] := by
  simp [receiversOf, List.filter_map, Function.comp_def]

/-- The senders are the items tagged `false`. -/
theorem mem_sendersOf {tl : List (Bool × K × α)} {x : K × α} :
    x ∈ sendersOf tl ↔ (false, x) ∈ tl := by
  simp only [sendersOf, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨b, y⟩, ⟨hy, hb⟩, rfl⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    exact hb ▸ hy
  · intro hx
    exact ⟨(false, x), ⟨hx, rfl⟩, rfl⟩

/-- The receivers are the items tagged `true`. -/
theorem mem_receiversOf {tl : List (Bool × K × α)} {x : K × α} :
    x ∈ receiversOf tl ↔ (true, x) ∈ tl := by
  simp only [receiversOf, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨b, y⟩, ⟨hy, hb⟩, rfl⟩
    exact hb ▸ hy
  · intro hx
    exact ⟨(true, x), ⟨hx, rfl⟩, rfl⟩

/-- There are at most as many senders as items. -/
theorem length_sendersOf_le (tl : List (Bool × K × α)) : (sendersOf tl).length ≤ tl.length := by
  rw [sendersOf, List.length_map]
  exact List.length_filter_le _ _

/-- The senders followed by the receivers are the items, in another order. -/
theorem perm_senders_append_receivers (tl : List (Bool × K × α)) :
    (sendersOf tl ++ receiversOf tl).Perm (tl.map Prod.snd) := by
  rw [sendersOf, receiversOf, ← List.map_append]
  refine List.Perm.map _ ?_
  refine List.perm_append_comm.trans ?_
  have h := List.filter_append_perm (fun it : Bool × K × α => it.1) tl
  simpa using h

/-- Balance by a key does not depend on the order of the items. -/
theorem FieldBalancedBy.perm [AddCommMonoid K] {key : α → β} {l l' : List (K × α)}
    (h : FieldBalancedBy key l) (hp : l.Perm l') : FieldBalancedBy key l' := by
  classical
  intro b
  rw [← h b]
  exact ((hp.filter _).map _).sum_eq.symm

/-- A tagged list balanced in the field is balanced with its senders first. -/
theorem fieldBalancedBy_senders_append_receivers [AddCommMonoid K] {key : α → β}
    {tl : List (Bool × K × α)} (h : FieldBalancedBy key (tl.map Prod.snd)) :
    FieldBalancedBy key (sendersOf tl ++ receiversOf tl) :=
  h.perm (perm_senders_append_receivers tl).symm

/-- A list of tagged items whose senders have multiplicities that are each the
image of an integer of absolute value at most `w` has senders with an integer
lift within `length * w`. -/
theorem intLift_sendersOf_of_forall [Ring K] (tl : List (Bool × K × α)) (w : ℕ)
    (h : ∀ it ∈ tl, it.1 = false → ∃ z : ℤ, it.2.1 = (z : K) ∧ z.natAbs ≤ w) :
    IntLift (sendersOf tl) (tl.length * w) := by
  refine (intLift_of_forall _ w fun x hx => ?_).mono
    (Nat.mul_le_mul_right w (length_sendersOf_le tl))
  exact h (false, x) (mem_sendersOf.mp hx) rfl

/-- **Membership and counting for a tagged list.** If a list of items tagged
with their role is balanced by `key` in a field of characteristic `p`, and its
senders have an integer lift within a weight `W < p`, then such a lift `S`
satisfies table balance against the receivers. -/
theorem exists_tableBalanceBy [Field K] {p : ℕ} [CharP K p] (key : α → β)
    {tl : List (Bool × K × α)} {W : ℕ} (hbal : FieldBalancedBy key (tl.map Prod.snd))
    (hlift : IntLift (sendersOf tl) W) (hW : W < p) :
    ∃ S : List (ℤ × α), S.map (fun it => ((it.1 : K), it.2)) = sendersOf tl ∧
      (S.map fun it => it.1.natAbs).sum ≤ W ∧ TableBalanceBy key S (receiversOf tl) := by
  obtain ⟨S, hS, hw⟩ := hlift
  refine ⟨S, hS, hw, tableBalanceBy_of_fieldBalancedBy key ?_ (Or.inr (lt_of_le_of_lt hw hW))⟩
  rw [hS]
  exact fieldBalancedBy_senders_append_receivers hbal

/-- **Membership and counting by message.** `exists_tableBalanceBy` with the
fingerprint polynomial as the key, for messages whose first `k` arguments fix
their length: every message the senders send with a nonzero net multiplicity
is the message of a receiver, and the receivers of one message have
multiplicities adding up to minus the image of its net sender multiplicity. -/
theorem exists_tableBalance_of_hasArity [Field K] {p : ℕ} [CharP K p]
    {tl : List (Bool × K × List K)} {W : ℕ} (hbal : FieldBalancedBy hornerPoly (tl.map Prod.snd))
    (hlift : IntLift (sendersOf tl) W) (hW : W < p) (k : ℕ) (arity : List K → ℕ)
    (harity : ∀ it ∈ tl, HasArity k arity it.2.2) :
    ∃ S : List (ℤ × List K), S.map (fun it => ((it.1 : K), it.2)) = sendersOf tl ∧
      (S.map fun it => it.1.natAbs).sum ≤ W ∧ TableBalanceBy id S (receiversOf tl) := by
  obtain ⟨S, hS, hw, htab⟩ := exists_tableBalanceBy hornerPoly hbal hlift hW
  refine ⟨S, hS, hw, htab.id_of_injOn (A := {m | HasArity k arity m}) (fun s hs => ?_)
    (fun t ht => harity (true, t) (mem_receiversOf.mp ht)) (hornerPoly_injOn_hasArity k arity)⟩
  have hmem : ((s.1 : K), s.2) ∈ sendersOf tl := by
    rw [← hS]
    exact List.mem_map_of_mem (f := fun it : ℤ × List K => ((it.1 : K), it.2)) hs
  exact harity (false, _) (mem_sendersOf.mp hmem)

end Tagged

end Cryptix.CertiFRI.Stark.Model
