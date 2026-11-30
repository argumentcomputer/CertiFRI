import CertiFriProofs.Theory.Stark.LookupRoles

/-!
# Channels with a fixed arity

The fingerprint of a message does not see trailing zeros, so integer balance
by message needs the messages to carry their length: `HasArity k arity m`
(`BalanceWeight.lean`) says that the first `k` arguments of `m` fix its
length. This file checks the common encoding: every message starts with a
channel tag, a constant, and every message of a channel has the number of
arguments the channel declares.

## Contents

* `chans : List (F × ℕ)`: the channels, each a tag and an arity.
  `chansOk chans`: the tags are pairwise distinct. `tagArityOk chans t n`:
  the tag `t` is declared with arity `n`.
* `chanArity ι chans`: the arity function on messages in the model: the arity
  of the channel whose tag is the first argument. `chanArity_tag`: on a
  declared tag it is the declared arity.
* `lookupArityOk`, `circuitArityOk`, `systemArityOk`: every lookup of every
  circuit has as first argument a constant node that is a declared tag, and as
  many arguments as that tag declares.
* `argsArityOk`, `preambleArityOk`: the same for the public claims and the
  messages of a preamble, which are data of the proof.
* `hasArity_circuitMsgsT`, `hasArity_batchMsgsT`, `hasArity_batchMsgs`: the
  messages of a system that passes the check, with a preamble that passes the
  check, have `HasArity 1 (chanArity ι chans)`.

## Assumptions

The equality test of `F` decides equality of the images: `∀ a b, (a == b) =
true ↔ ι a = ι b` (`Refines.beq_iff`).
-/

namespace CertiFri.Stark.Model

open CertiFri.Stark

variable {F K D : Type}

/-! ## The checks -/

section Checks

variable [BEq F]

/-- The tag `t` is declared with arity `n`. -/
def tagArityOk (chans : List (F × ℕ)) (t : F) (n : ℕ) : Bool :=
  chans.any fun c => (c.1 == t) && (c.2 == n)

/-- The tags of the channels are pairwise distinct. -/
def chansOk : List (F × ℕ) → Bool
  | [] => true
  | c :: cs => cs.all (fun c' => !(c.1 == c'.1)) && chansOk cs

/-- The first argument of the lookup is a constant node that is a declared
tag, with the arity of the lookup. -/
def lookupArityOk (chans : List (F × ℕ)) (nodes : Array (Node F)) (l : Lookup) : Bool :=
  match l.args[0]? with
  | some a =>
    match nodes[a]? with
    | some (Node.const t) => tagArityOk chans t l.args.size
    | _ => false
  | none => false

/-- Every lookup of the circuit passes `lookupArityOk`. -/
def circuitArityOk (chans : List (F × ℕ)) (c : Circuit F) : Bool :=
  c.graph.lookups.all (lookupArityOk chans c.graph.nodes)

/-- The tags are distinct and every lookup of every circuit passes
`lookupArityOk`. -/
def systemArityOk (chans : List (F × ℕ)) (sys : System F D) : Bool :=
  chansOk chans && sys.circuits.all (circuitArityOk chans)

/-- The first argument of a claim or a message is a declared tag, with its
arity. -/
def argsArityOk (chans : List (F × ℕ)) (args : Array F) : Bool :=
  match args[0]? with
  | some t => tagArityOk chans t args.size
  | none => false

/-- Every public claim and every message of the preamble passes
`argsArityOk`. -/
def preambleArityOk (chans : List (F × ℕ)) (pre : BatchPreamble F D) : Bool :=
  pre.headers.all (fun h => h.claims.all (argsArityOk chans)) &&
    pre.messages.all fun m => argsArityOk chans m.args

end Checks

/-! ## The arity in the model -/

section Model

variable [BEq F]

open Classical in
/-- The arity of a message whose first argument is `x`: the arity of the first
channel whose tag has image `x`, and zero if there is none. -/
noncomputable def chanArity (ι : F → K) (chans : List (F × ℕ)) : List K → ℕ
  | [x] => ((chans.find? fun c => decide (ι c.1 = x)).map Prod.snd).getD 0
  | _ => 0

open Classical in
/-- With distinct tags, the first channel whose tag has the image of the tag of
a declared channel is that channel. -/
private theorem map_find?_tag (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {t : F} : ∀ {chans : List (F × ℕ)}, chansOk chans = true → ∀ c ∈ chans, ι c.1 = ι t →
      (chans.find? fun c => decide (ι c.1 = ι t)).map Prod.snd = some c.2
  | [], _, c, hc, _ => by cases hc
  | d :: ds, hok, c, hc, hι => by
    simp only [chansOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hok
    rw [List.find?_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [decide_eq_true hι, Option.map_some]
    · have hd : ι d.1 ≠ ι t := by
        intro hd
        have h := hok.1 c hc
        rw [(hbeq _ _).mpr (hd.trans hι.symm)] at h
        cases h
      rw [decide_eq_false hd]
      exact map_find?_tag ι hbeq hok.2 c hc hι

/-- **The arity of a declared tag.** With distinct tags and an equality test
that decides equality of the images, the arity of a message whose first
argument is the image of a declared tag is the declared arity. -/
theorem chanArity_tag (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {chans : List (F × ℕ)} (hok : chansOk chans = true) {t : F} {n : ℕ}
    (ht : tagArityOk chans t n = true) : chanArity ι chans [ι t] = n := by
  classical
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp ht
  rw [Bool.and_eq_true] at hct
  have hn : c.2 = n := beq_iff_eq.mp hct.2
  have hι : ι c.1 = ι t := (hbeq _ _).mp hct.1
  change ((chans.find? fun c => decide (ι c.1 = ι t)).map Prod.snd).getD 0 = n
  rw [map_find?_tag ι hbeq hok c hc hι, hn]
  rfl

/-- A message whose first argument is the image of a declared tag of arity its
length has its length fixed by its first argument. -/
theorem hasArity_of_tag (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {chans : List (F × ℕ)} (hok : chansOk chans = true) {t : F} {m : List K}
    (ht : tagArityOk chans t m.length = true) (hm : m.take 1 = [ι t]) :
    HasArity 1 (chanArity ι chans) m := by
  refine ⟨?_, ?_⟩
  · rcases m with _ | ⟨x, m⟩
    · cases hm
    · exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [hm, chanArity_tag ι hbeq hok ht]

/-- A claim or a message that passes `argsArityOk` has its length fixed by its
first argument. -/
theorem hasArity_of_argsArityOk (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {chans : List (F × ℕ)} (hok : chansOk chans = true) {args : Array F}
    (h : argsArityOk chans args = true) : HasArity 1 (chanArity ι chans) (args.toList.map ι) := by
  unfold argsArityOk at h
  split at h
  · next t ht =>
    refine hasArity_of_tag ι hbeq hok (t := t) (by rwa [List.length_map, Array.length_toList]) ?_
    rcases args with ⟨_ | ⟨x, l⟩⟩
    · cases ht
    · simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      rfl
  · cases h

end Model

/-! ## The messages of a system -/

section Messages

variable [BEq F] [CommRing K]

/-- A circuit of a system that passes the check, read by position, passes the
check: out of range it is the default circuit, which has no lookup. -/
theorem circuitArityOk_getD {chans : List (F × ℕ)} {sys : System F D}
    (h : sys.circuits.all (circuitArityOk chans) = true) (i : ℕ) :
    circuitArityOk chans (sys.circuits.getD i default) = true := by
  rw [Array.getD_eq_getD_getElem?]
  cases hi : sys.circuits[i]? with
  | none => rw [Option.getD_none]; with_unfolding_all rfl
  | some c => exact Array.all_eq_true_iff_forall_mem.mp h c (Array.mem_of_getElem? hi)

/-- **The messages of a circuit have their arity.** If the circuit passes the
check, every message it sends on any row has its length fixed by its first
argument. -/
theorem hasArity_circuitMsgsT (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {chans : List (F × ℕ)} (hok : chansOk chans = true) {c : Circuit F}
    (hc : circuitArityOk chans c = true) (recv : Lookup → Bool) (rows : ℕ → RowValues K)
    (n : ℕ) : ∀ it ∈ circuitMsgsT ι c recv rows n, HasArity 1 (chanArity ι chans) it.2.2 := by
  intro it hit
  obtain ⟨r, -, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
  have hla := Array.all_eq_true_iff_forall_mem.mp hc l (Array.mem_toList_iff.mp hl)
  unfold lookupArityOk at hla
  split at hla
  · next a ha =>
    split at hla
    · next t hnode =>
      refine hasArity_of_tag ι hbeq hok (t := t)
        (by rwa [List.length_map, Array.length_toList]) ?_
      rcases hargs : l.args with ⟨_ | ⟨a', as⟩⟩
      · rw [hargs] at ha
        cases ha
      · rw [hargs] at ha
        simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        simpa [Array.getD_eq_getD_getElem?] using getD_sweep_const ι _ (rows r) hnode
    · cases hla
  · cases hla

/-- **The messages of a batch have their arity.** For a system and a preamble
that pass the checks, every message of the batch, on any rows, has its length
fixed by its first argument. -/
theorem hasArity_batchMsgsT (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {chans : List (F × ℕ)} {sys : System F D} (hsys : systemArityOk chans sys = true)
    {pre : BatchPreamble F D} (hpre : preambleArityOk chans pre = true)
    (recv : Circuit F → Lookup → Bool) (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) :
    ∀ it ∈ batchMsgsT ι sys recv rowsOf pre, HasArity 1 (chanArity ι chans) it.2.2 := by
  rw [systemArityOk, Bool.and_eq_true] at hsys
  rw [preambleArityOk, Bool.and_eq_true] at hpre
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨h, hh, hit⟩ := List.mem_flatMap.mp hit
    have hclaims := Array.all_eq_true_iff_forall_mem.mp hpre.1 h (Array.mem_toList_iff.mp hh)
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      exact hasArity_of_argsArityOk ι hbeq hsys.1
        (Array.all_eq_true_iff_forall_mem.mp hclaims c (Array.mem_toList_iff.mp hc))
    · obtain ⟨p, -, hit⟩ := List.mem_flatMap.mp hit
      exact hasArity_circuitMsgsT ι hbeq hsys.1 (circuitArityOk_getD hsys.2 p.1) _ _ _ it hit
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    exact hasArity_of_argsArityOk ι hbeq hsys.1
      (Array.all_eq_true_iff_forall_mem.mp hpre.2 m (Array.mem_toList_iff.mp hm))

/-- `hasArity_batchMsgsT` for the messages without tags. -/
theorem hasArity_batchMsgs (ι : F → K) (hbeq : ∀ a b, (a == b) = true ↔ ι a = ι b)
    {chans : List (F × ℕ)} {sys : System F D} (hsys : systemArityOk chans sys = true)
    {pre : BatchPreamble F D} (hpre : preambleArityOk chans pre = true)
    (rowsOf : ShardHeader F D → ℕ × ℕ → ℕ → RowValues K) :
    ∀ it ∈ batchMsgs ι sys rowsOf pre, HasArity 1 (chanArity ι chans) it.2 := by
  intro it hit
  rw [← map_snd_batchMsgsT ι sys (fun _ _ => false)] at hit
  obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hit
  exact hasArity_batchMsgsT ι hbeq hsys hpre _ rowsOf it' hit'

end Messages

end CertiFri.Stark.Model
