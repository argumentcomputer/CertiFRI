import CryptixProofs.CertiFRI.P3.PinnedWalkStep
import CryptixProofs.CertiFRI.Exec.Stark.Encode
import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.ShardGoodPinned
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSponge

/-!
# The grammar of the binary pinned byte-level verifier

`pinnedGrammar P key sys`: the grammar (`TranscriptSim.Grammar`) of the transcript of
`Stark.verifyBatchPinned false` (`Cryptix/CertiFRI/Stark/Pinned.lean`) for the system `sys` of the key
`key` and the size bounds of the profile `P`. A round is what the verifier absorbs between two
squeezes. The rounds of the chain of shard `k` are:

| round | message | samples |
|---|---|---|
| `0` | `batchFirstMessage sys preamble` | `z₀` |
| `1` | `pinnedMessage` (extension elements) | `β` |
| `2` | `[ext β]` | `γ` |
| `3` | `[ext γ, observeNat k] ++ secondMessage proof` | `α` |
| `4` | `[digest quotientCommit]` | `ζ` |
| `5` | the claimed values of the opening claims | `kCol + kOpen` extension elements |
| `6 + r`, `r < R` | `[digest commit_r]`, then the witness if `commitPowBits ≠ 0` | a word if `commitPowBits ≠ 0`, the folding challenge |
| `6 + R` | `finalMessage R finalPoly`, then the witness if `queryPowBits ≠ 0` | a word if `queryPowBits ≠ 0`, `numQueries` words |

Every shard starts from the state after `γ` is observed, so the rounds `0` to `2` are shared and
round `3` absorbs the position of the shard. The number of folding rounds `R`, `kCol` and `kOpen`
are those of the opening shape of the shard, `starkShapePinned` of its header (`histShape`): the
preamble is decoded from round `0` (`decodeBy`, injective by `batchFirstMessage_injective`) and
the position of the shard from round `3`. A proof-of-work check with zero bits neither absorbs
nor samples. The messages of rounds `1` and `5` are never empty for a proof that passes the shape
checks of a system whose circuits have a main column, so no round is empty.

## Parsing

`parse hist bytes` is the message `m` of the round after `hist` that the grammar admits
(`Valid`) and whose bytes are `bytes`, chosen classically. The admitted messages of a round have
encodings that determine them:

* round `0`: the first messages of preambles within the size bounds; the byte encoding of
  `batchFirstMessage` is prefix-decodable (`BPD`, mirroring `Exec/Stark/Encode.lean` at the
  level of bytes: an observation of a known kind is determined by its bytes);
* the other rounds: the messages whose kinds are those of the round (`KindsAt`), which the total
  width in bytes determines; equal kinds and bytes give equal messages
  (`obs3ListBytes_injective`).
-/

namespace Cryptix.CertiFRI.P3.PinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript

/-! ## Observations of a known kind are determined by their bytes -/

section Bytes

/-- An observation and what follows it, of the same kind, followed by anything, give the same
bytes only if the observations agree and the rest gives the same bytes. -/
theorem bytes_cons_inj {o o' : Observation Goldilocks GoldilocksExt3 Digest} {m m' : RawMsg}
    {r r' : ByteArray}
    (h : obs3ListBytes (o :: m) ++ r = obs3ListBytes (o' :: m') ++ r')
    (hk : obs3Kind o = obs3Kind o') :
    o = o' ∧ obs3ListBytes m ++ r = obs3ListBytes m' ++ r' := by
  simp only [obs3ListBytes, ByteArray.append_assoc] at h
  obtain ⟨h₁, h₂⟩ := byteArray_append_inj h
    (by rw [obs3Bytes_size, obs3Bytes_size]; exact obs3Width_eq_of_kind hk)
  refine ⟨?_, h₂⟩
  have := obs3ListBytes_injective (l₁ := [o]) (l₂ := [o']) (by simp [hk])
    (by simp only [obs3ListBytes, ByteArray.append_empty]; exact h₁)
  exact List.head_eq_of_cons_eq this

/-- Lists of observations of the same kinds, followed by anything. -/
theorem bytes_append_inj {l l' m m' : RawMsg} {r r' : ByteArray}
    (hk : l.map obs3Kind = l'.map obs3Kind)
    (h : obs3ListBytes (l ++ m) ++ r = obs3ListBytes (l' ++ m') ++ r') :
    l = l' ∧ obs3ListBytes m ++ r = obs3ListBytes m' ++ r' := by
  rw [obs3ListBytes_append, obs3ListBytes_append, ByteArray.append_assoc,
    ByteArray.append_assoc] at h
  exact obs3ListBytes_append_inj hk h

/-- An encoding into observations is *prefix-decodable at the level of bytes* on the inputs
that satisfy `valid`: the bytes of an encoding followed by anything determine the input and the
bytes of what follows. -/
def BPD {α : Type} (valid : α → Prop) (enc : α → RawMsg) : Prop :=
  ∀ a a', valid a → valid a' → ∀ (m m' : RawMsg) (r r' : ByteArray),
    obs3ListBytes (enc a ++ m) ++ r = obs3ListBytes (enc a' ++ m') ++ r' →
      a = a' ∧ obs3ListBytes m ++ r = obs3ListBytes m' ++ r'

theorem BPD.flatMap {α : Type} {valid : α → Prop} {enc : α → RawMsg} (h : BPD valid enc) :
    ∀ l l' : List α, l.length = l'.length → (∀ a ∈ l, valid a) → (∀ a ∈ l', valid a) →
      ∀ (m m' : RawMsg) (r r' : ByteArray),
        obs3ListBytes (l.flatMap enc ++ m) ++ r = obs3ListBytes (l'.flatMap enc ++ m') ++ r' →
          l = l' ∧ obs3ListBytes m ++ r = obs3ListBytes m' ++ r' := by
  intro l
  induction l with
  | nil =>
    intro l' hlen _ _ m m' r r' e
    obtain rfl : l' = [] := List.length_eq_zero_iff.mp hlen.symm
    exact ⟨rfl, e⟩
  | cons a l ih =>
    intro l' hlen hl hl' m m' r r' e
    cases l' with
    | nil => cases hlen
    | cons a' l' =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
      obtain ⟨ha, e₁⟩ := h a a' (hl a List.mem_cons_self) (hl' a' List.mem_cons_self) _ _ _ _ e
      obtain ⟨ht, e₂⟩ := ih l' (Nat.succ.inj hlen) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) m m' r r' e₁
      exact ⟨by rw [ha, ht], e₂⟩

/-- One observation of a fixed kind, by a function injective on the valid inputs. -/
theorem bpd_singleton {α : Type} {valid : α → Prop}
    {f : α → Observation Goldilocks GoldilocksExt3 Digest}
    {κ : Fin 3} (hk : ∀ a, obs3Kind (f a) = κ)
    (hf : ∀ a a', valid a → valid a' → f a = f a' → a = a') : BPD valid fun a => [f a] := by
  intro a a' ha ha' m m' r r' e
  rw [List.singleton_append, List.singleton_append] at e
  obtain ⟨e₁, e₂⟩ := bytes_cons_inj e (by rw [hk, hk])
  exact ⟨hf a a' ha ha' e₁, e₂⟩

theorem map_append_inj {α : Type} {valid : α → Prop}
    {f : α → Observation Goldilocks GoldilocksExt3 Digest} {κ : Fin 3}
    (hk : ∀ a, obs3Kind (f a) = κ) (hf : ∀ a a', valid a → valid a' → f a = f a' → a = a')
    {l l' : List α} (hlen : l.length = l'.length) (hl : ∀ a ∈ l, valid a)
    (hl' : ∀ a ∈ l', valid a) {m m' : RawMsg} {r r' : ByteArray}
    (e : obs3ListBytes (l.map f ++ m) ++ r = obs3ListBytes (l'.map f ++ m') ++ r') :
    l = l' ∧ obs3ListBytes m ++ r = obs3ListBytes m' ++ r' :=
  (bpd_singleton hk hf).flatMap l l' hlen hl hl' m m' r r'
    (by rw [← List.map_eq_flatMap, ← List.map_eq_flatMap]; exact e)

variable {N : ℕ} (hNp : N < Goldilocks.order)
include hNp

theorem fieldOfNat_inj_goldilocks {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : (fieldOfNat a : Goldilocks) = fieldOfNat b) : a = b :=
  Fp3Model.natCast_inj_le hNp a b ha hb (by
    rw [← toModel_fieldOfNat goldilocksBase_refines_fp3 a,
      ← toModel_fieldOfNat goldilocksBase_refines_fp3 b, h])

theorem observeNat_inj_goldilocks {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : (observeNat a : Observation Goldilocks GoldilocksExt3 Digest) = observeNat b) : a = b :=
  fieldOfNat_inj_goldilocks hNp ha hb (Observation.base.inj h)

theorem BPD.lengthPrefixed {α : Type} {valid : α → Prop} {enc : α → RawMsg}
    (h : BPD valid enc) :
    BPD (fun l : List α => l.length ≤ N ∧ ∀ a ∈ l, valid a)
      fun l => observeNat l.length :: l.flatMap enc := by
  intro l l' hl hl' m m' r r' e
  rw [List.cons_append, List.cons_append] at e
  obtain ⟨e₁, e₂⟩ := bytes_cons_inj e (by rw [obs3Kind_observeNat, obs3Kind_observeNat])
  exact h.flatMap l l' (observeNat_inj_goldilocks hNp hl.1 hl'.1 e₁) hl.2 hl'.2 m m' r r' e₂

theorem bpd_claim :
    BPD (fun c : Array Goldilocks => c.size ≤ N) fun c =>
      (observeNat c.size :: c.toList.map .base : RawMsg) := by
  intro c c' hc hc' m m' r r' e
  rw [List.cons_append, List.cons_append] at e
  obtain ⟨e₁, e₂⟩ := bytes_cons_inj e (by rw [obs3Kind_observeNat, obs3Kind_observeNat])
  obtain ⟨hl, e₃⟩ := map_append_inj (valid := fun _ => True) (κ := 0) (fun _ => rfl)
    (fun _ _ _ _ => Observation.base.inj) (observeNat_inj_goldilocks hNp hc hc' e₁)
    (fun _ _ => trivial) (fun _ _ => trivial) e₂
  exact ⟨Array.toList_inj.mp hl, e₃⟩

theorem bpd_claims :
    BPD (fun cs : Array (Array Goldilocks) => cs.size ≤ N ∧ ∀ c ∈ cs, c.size ≤ N)
      (claimsMessage : Array (Array Goldilocks) → RawMsg) := by
  intro cs cs' hcs hcs' m m' r r' e
  obtain ⟨hl, e⟩ := (bpd_claim hNp).lengthPrefixed hNp cs.toList cs'.toList
    ⟨hcs.1, fun c hc => hcs.2 c (Array.mem_toList_iff.mp hc)⟩
    ⟨hcs'.1, fun c hc => hcs'.2 c (Array.mem_toList_iff.mp hc)⟩ m m' r r' e
  exact ⟨Array.toList_inj.mp hl, e⟩

omit hNp in
theorem one_ne_zero_exec {F K : Type} [FieldOps F] [Field K] (r : Refines F K) : (1 : F) ≠ 0 := by
  intro h
  have e := congrArg r.toModel h
  rw [r.map_one, r.map_zero] at e
  exact one_ne_zero e

omit hNp in
theorem bit_inj_exec {F EF D K : Type} [FieldOps F] [Field K] (r : Refines F K) {a a' : Bool}
    (h : (.base (if a then 1 else 0) : Observation F EF D) = .base (if a' then 1 else 0)) :
    a = a' := by
  have e := Observation.base.inj h
  cases a <;> cases a'
  · rfl
  · exact absurd e.symm (one_ne_zero_exec r)
  · exact absurd e (one_ne_zero_exec r)
  · rfl

/-- The header of a shard, as the first message of a batch holds it. -/
def headerEnc (h : ShardHeader Goldilocks Digest) : RawMsg :=
  activeMessage h.active ++ .digest h.stage1Commit :: observeNat h.logDegrees.size ::
    (h.logDegrees.toList.map observeNat ++ claimsMessage h.claims)

/-- A message of a batch, as the first message of a batch holds it. -/
def messageEnc (m : BatchMessage Goldilocks) : RawMsg :=
  observeNat m.args.size :: (m.args.toList.map .base ++ [.base m.multiplicity])

omit hNp in
theorem batchFirstMessage_eq (sys : System Goldilocks Digest)
    (p : BatchPreamble Goldilocks Digest) :
    (batchFirstMessage sys p : RawMsg) = (shapeMessage sys ++ fixedMessage sys) ++
      ((observeNat p.headers.toList.length :: p.headers.toList.flatMap headerEnc) ++
        ((observeNat p.messages.toList.length :: p.messages.toList.flatMap messageEnc) ++ [])) := by
  simp only [batchFirstMessage, Array.length_toList, List.append_assoc,
    List.nil_append,
    List.append_nil, List.cons_append]
  rfl

theorem bpd_header {sys : System Goldilocks Digest} {B : Bounds} (hN : BoundsLE sys B N) :
    BPD (HeaderOk sys B) headerEnc := by
  intro h h' hh hh' m m' r r' e
  simp only [headerEnc, activeMessage, List.append_assoc, List.cons_append] at e
  obtain ⟨ha, e⟩ := map_append_inj (valid := fun _ => True) (κ := 0) (fun _ => rfl)
    (fun _ _ _ _ hb => bit_inj_exec goldilocksBase_refines_fp3 hb) (l := h.active.toList)
    (l' := h'.active.toList)
    (by rw [Array.length_toList, Array.length_toList, hh.active, hh'.active])
    (fun _ _ => trivial) (fun _ _ => trivial) e
  obtain ⟨hd, e⟩ := bytes_cons_inj e rfl
  obtain ⟨hn, e⟩ := bytes_cons_inj e (by rw [obs3Kind_observeNat, obs3Kind_observeNat])
  have hsz : ∀ {g : ShardHeader Goldilocks Digest}, HeaderOk sys B g → g.logDegrees.size ≤ N := by
    intro g hg
    rw [hg.logDegrees]
    calc (activeIndices g.active).length
        ≤ (List.range g.active.size).length := List.length_filter_le _ _
      _ = sys.circuits.size := by rw [List.length_range, hg.active]
      _ ≤ N := hN.circuits
  have hle : ∀ {g : ShardHeader Goldilocks Digest}, HeaderOk sys B g →
      ∀ x ∈ g.logDegrees.toList, x ≤ N := by
    intro g hg x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hg.logDegree_le i
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi),
      Option.getD_some] at this
    rw [Array.getElem_toList]
    exact this.trans hN.logDegree
  have hlen : h.logDegrees.toList.length = h'.logDegrees.toList.length :=
    observeNat_inj_goldilocks hNp (hsz hh) (hsz hh') hn
  obtain ⟨hl, e⟩ := map_append_inj (valid := fun x => x ≤ N) (κ := 0) (f := observeNat)
    (fun _ => rfl) (fun _ _ ha hb => observeNat_inj_goldilocks hNp ha hb) hlen (hle hh) (hle hh') e
  obtain ⟨hc, e⟩ := bpd_claims hNp h.claims h'.claims
    ⟨hh.claims.trans hN.claims, fun c hc => (hh.claim_len c hc).trans hN.len⟩
    ⟨hh'.claims.trans hN.claims, fun c hc => (hh'.claim_len c hc).trans hN.len⟩ m m' r r' e
  refine ⟨?_, e⟩
  cases h
  cases h'
  simp only [ShardHeader.mk.injEq]
  exact ⟨Array.toList_inj.mp ha, Observation.digest.inj hd, Array.toList_inj.mp hl, hc⟩

theorem bpd_message : BPD (fun m : BatchMessage Goldilocks => m.args.size ≤ N) messageEnc := by
  intro x x' hx hx' m m' r r' e
  simp only [messageEnc] at e
  obtain ⟨hargs, e⟩ := bpd_claim hNp x.args x'.args hx hx' ([.base x.multiplicity] ++ m)
    ([.base x'.multiplicity] ++ m') r r'
    (by simpa only [List.cons_append, List.append_assoc] using e)
  rw [List.singleton_append, List.singleton_append] at e
  obtain ⟨hmul, e⟩ := bytes_cons_inj e rfl
  refine ⟨?_, e⟩
  cases x
  cases x'
  simp only [BatchMessage.mk.injEq]
  exact ⟨hargs, Observation.base.inj hmul⟩

/-- **The bytes of the first message of the batch verifier determine the preamble**, within the
size bounds. -/
theorem batchFirstMessage_bytes_injective {sys : System Goldilocks Digest} {B : Bounds}
    (hN : BoundsLE sys B N) {p p' : BatchPreamble Goldilocks Digest} (hp : PreOk sys B p)
    (hp' : PreOk sys B p')
    (heq : obs3ListBytes (batchFirstMessage sys p : RawMsg) =
      obs3ListBytes (batchFirstMessage sys p')) : p = p' := by
  have e : obs3ListBytes (batchFirstMessage sys p : RawMsg) ++ ByteArray.empty =
      obs3ListBytes (batchFirstMessage sys p' : RawMsg) ++ ByteArray.empty := by
    rw [heq]
  rw [batchFirstMessage_eq, batchFirstMessage_eq] at e
  obtain ⟨-, e⟩ := bytes_append_inj rfl e
  obtain ⟨hhs, e⟩ := (bpd_header hNp hN).lengthPrefixed hNp p.headers.toList p'.headers.toList
    ⟨hp.shards.trans hN.shards, fun h hh => hp.header h (Array.mem_toList_iff.mp hh)⟩
    ⟨hp'.shards.trans hN.shards, fun h hh => hp'.header h (Array.mem_toList_iff.mp hh)⟩ _ _ _ _ e
  obtain ⟨hms, -⟩ := (bpd_message hNp).lengthPrefixed hNp p.messages.toList p'.messages.toList
    ⟨hp.messages.trans hN.messages,
      fun m hm => (hp.message_len m (Array.mem_toList_iff.mp hm)).trans hN.len⟩
    ⟨hp'.messages.trans hN.messages,
      fun m hm => (hp'.message_len m (Array.mem_toList_iff.mp hm)).trans hN.len⟩ [] [] _ _ e
  cases p
  cases p'
  simp only [BatchPreamble.mk.injEq]
  exact ⟨Array.toList_inj.mp hhs, Array.toList_inj.mp hms⟩

end Bytes

/-! ## The grammar -/

section Grammar

/-- The number of bytes of an observation of kind `k`. -/
def kindWidth (k : Fin 3) : ℕ := if k = 0 then 8 else if k = 1 then 24 else 32

/-- The number of bytes of observations of the kinds `ks`. -/
def kindsWidth (ks : List (Fin 3)) : ℕ := (ks.map kindWidth).sum

theorem obs3Width_eq_kindWidth (o : Observation Goldilocks GoldilocksExt3 Digest) :
    obs3Width o = kindWidth (obs3Kind o) := by
  cases o <;> rfl

theorem size_obs3ListBytes (m : RawMsg) : (obs3ListBytes m).size = kindsWidth (m.map obs3Kind) := by
  rw [obs3ListBytes_size, kindsWidth, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun o _ => obs3Width_eq_kindWidth o)

@[simp] theorem kindsWidth_nil : kindsWidth [] = 0 := rfl

@[simp] theorem kindsWidth_cons (k : Fin 3) (ks : List (Fin 3)) :
    kindsWidth (k :: ks) = kindWidth k + kindsWidth ks := by
  simp [kindsWidth]

@[simp] theorem kindsWidth_append (ks ks' : List (Fin 3)) :
    kindsWidth (ks ++ ks') = kindsWidth ks + kindsWidth ks' := by
  simp [kindsWidth]

@[simp] theorem kindsWidth_replicate (n : ℕ) (k : Fin 3) :
    kindsWidth (List.replicate n k) = n * kindWidth k := by
  simp [kindsWidth, List.map_replicate, List.sum_replicate]

@[simp] theorem kindWidth_zero : kindWidth 0 = 8 := rfl
@[simp] theorem kindWidth_one : kindWidth 1 = 24 := rfl
@[simp] theorem kindWidth_two : kindWidth 2 = 32 := rfl

variable (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest)

/-- The preamble the first message of a batch encodes, within the size bounds of `P`. -/
noncomputable def decodePre (m0 : RawMsg) : Option (BatchPreamble Goldilocks Digest) :=
  decodeBy (batchFirstMessage (EF := GoldilocksExt3) sys) (PreOk sys P.bounds.toBounds) m0

/-- The position of the shard that round `3` absorbs. -/
noncomputable def shardOf (m3 : RawMsg) : ℕ :=
  (batchVariant (EF := GoldilocksExt3) sys P.bounds.toBounds
    (Admissible.boundsMax sys P.bounds)).shard m3

/-- The opening shape of the shard whose chain begins with the rounds `hist`: the pinned shape
of the header of the shard that round `3` names, in the preamble that round `0` encodes. -/
noncomputable def histShape (hist : List RawMsg) : ClaimShape :=
  match (decodePre P sys (hist.getD 0 [])).bind
      (fun pre => pre.headers[shardOf P sys (hist.getD 3 [])]?) with
  | none => []
  | some h => starkShapePinned sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
      h.active h.logDegrees

/-- The number of extension elements the tensor schedule draws for the shape `shape`. -/
def tensorCount (params : FriParams) (shape : ClaimShape) : ℕ :=
  tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)

/-- The samples of round `j` of a shard with opening shape `shape`. -/
def schedAt (params : FriParams) (shape : ClaimShape) : ℕ → List Bool
  | 0 | 1 | 2 | 3 | 4 => [true]
  | 5 => List.replicate (tensorCount params shape) true
  | j + 6 =>
    if j < numRounds params shape then
      (if params.commitPowBits = 0 then [] else [false]) ++ [true]
    else if j = numRounds params shape then
      (if params.queryPowBits = 0 then [] else [false]) ++ List.replicate params.numQueries false
    else []

/-- The kinds of the message of round `j ≥ 1` of a shard with opening shape `shape`. -/
def KindsAt (params : FriParams) (shape : ClaimShape) : ℕ → List (Fin 3) → Prop
  | 0, _ => False
  | 1, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | 2, ks => ks = [1]
  | 3, ks => ∃ n, ks = 1 :: 0 :: 2 :: List.replicate n 1
  | 4, ks => ks = [2]
  | 5, ks => ks ≠ [] ∧ ks = List.replicate ks.length 1
  | j + 6, ks =>
    if j < numRounds params shape then ks = 2 :: (if params.commitPowBits = 0 then [] else [0])
    else j = numRounds params shape ∧ ks ≠ [] ∧ ∃ a, ks = List.replicate a 1 ++
      List.replicate (numRounds params shape) 0 ++ (if params.queryPowBits = 0 then [] else [0])

/-- The messages the grammar admits after the rounds `hist`. -/
def Valid (hist : List RawMsg) (m : RawMsg) : Prop :=
  if hist.length = 0 then
    ∃ pre, PreOk sys P.bounds.toBounds pre ∧ m = batchFirstMessage sys pre
  else KindsAt sys.fri (histShape P sys hist) hist.length (m.map obs3Kind)

open Classical in
/-- **The grammar of the binary pinned byte-level verifier.** -/
noncomputable def pinnedGrammar : Grammar where
  initBytes := (v6BatchInit key).input
  parse hist bytes :=
    if h : ∃ m, Valid P sys hist m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
    else none
  sched L := match L.length with
    | 0 => []
    | j + 1 => schedAt sys.fri (histShape P sys L) j
  maxDigests := P.bounds.shards + 1

theorem pinnedGrammar_maxDigests : (pinnedGrammar P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

theorem pinnedGrammar_initBytes_size : 32 ≤ (pinnedGrammar P key sys).initBytes.size := by
  show 32 ≤ (v6BatchInit key).input.size
  unfold v6BatchInit
  show 32 ≤ ([observeNat 3, observeNat 2, .digest key.vkDigest].foldl ChallengerState.observe3
    (ChallengerState.new (v6Seed key.params))).input.size
  simp only [List.foldl_cons, List.foldl_nil, observe3_eq, ChallengerState.observeBytes,
    ByteArray.size_append, obs3Bytes, digest_toBytes_size]
  omega

theorem pinnedGrammar_sched (ms : ℕ → RawMsg) (i : ℕ) :
    (pinnedGrammar P key sys).sched (histOf ms (i + 1)) =
      schedAt sys.fri (histShape P sys (histOf ms (i + 1))) i := by
  show (match (histOf ms (i + 1)).length with
    | 0 => []
    | j + 1 => schedAt sys.fri (histShape P sys (histOf ms (i + 1))) j) = _
  rw [length_histOf]

theorem kindsAt_unique {params : FriParams} {shape : ClaimShape} {j : ℕ} {ks ks' : List (Fin 3)}
    (h : KindsAt params shape j ks) (h' : KindsAt params shape j ks')
    (hw : kindsWidth ks = kindsWidth ks') : ks = ks' := by
  rcases j with _ | _ | _ | _ | _ | _ | j
  · exact h.elim
  · simp only [KindsAt] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · simp only [KindsAt] at h h'
    rw [h, h']
  · simp only [KindsAt] at h h'
    obtain ⟨n, rfl⟩ := h
    obtain ⟨n', rfl⟩ := h'
    simp only [kindsWidth_cons, kindsWidth_replicate, kindWidth_one, kindWidth_zero,
      kindWidth_two] at hw
    have : n = n' := by omega
    rw [this]
  · simp only [KindsAt] at h h'
    rw [h, h']
  · simp only [KindsAt] at h h'
    replace h := h.2
    replace h' := h'.2
    have hl : ks.length = ks'.length := by
      rw [h, h'] at hw
      simp only [kindsWidth_replicate, kindWidth_one] at hw
      omega
    rw [h, h', hl]
  · simp only [KindsAt] at h h'
    by_cases hj : j < numRounds params shape
    · simp only [hj, ↓reduceIte] at h h'
      rw [h, h']
    · simp only [hj, ↓reduceIte] at h h'
      obtain ⟨-, -, a, rfl⟩ := h
      obtain ⟨-, -, a', rfl⟩ := h'
      simp only [kindsWidth_append, kindsWidth_replicate, kindWidth_one] at hw
      have : a = a' := by omega
      rw [this]

theorem kindsAt_nil {params : FriParams} {shape : ClaimShape} :
    ∀ j, ¬ KindsAt params shape j []
  | 0, h => h
  | 1, h => h.1 rfl
  | 2, h => by cases h
  | 3, h => by obtain ⟨n, hn⟩ := h; cases hn
  | 4, h => by cases h
  | 5, h => h.1 rfl
  | j + 6, h => by
    simp only [KindsAt] at h
    by_cases hj : j < numRounds params shape <;> simp [hj] at h

variable {P sys}

/-- **The admitted messages are determined by their bytes.** -/
theorem valid_unique {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    {hist : List RawMsg} {m m' : RawMsg} (h : Valid P sys hist m) (h' : Valid P sys hist m')
    (e : obs3ListBytes m = obs3ListBytes m') : m = m' := by
  unfold Valid at h h'
  split_ifs at h h' with h0
  · obtain ⟨pre, hpre, rfl⟩ := h
    obtain ⟨pre', hpre', rfl⟩ := h'
    rw [batchFirstMessage_bytes_injective hNp hN hpre hpre' e]
  · have hk := kindsAt_unique h h' (by rw [← size_obs3ListBytes, ← size_obs3ListBytes, e])
    exact obs3ListBytes_injective hk e

open Classical in
theorem pinnedGrammar_parse {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {hist : List RawMsg} {m : RawMsg} (h : Valid P sys hist m) :
    (pinnedGrammar P key sys).parse hist (obs3ListBytes m) = some m := by
  show (if h : ∃ m', Valid P sys hist m' ∧ obs3ListBytes m' = obs3ListBytes m then
    some (Classical.choose h) else none) = some m
  split
  · next hex =>
    exact congrArg some (valid_unique hN hNp (Classical.choose_spec hex).1 h
      (Classical.choose_spec hex).2)
  · next hex => exact absurd ⟨m, h, rfl⟩ hex

open Classical in
/-- A parsed message is admitted and has the parsed bytes. -/
theorem pinnedGrammar_parse_spec {hist : List RawMsg} {b : ByteArray} {m : RawMsg}
    (h : (pinnedGrammar P key sys).parse hist b = some m) :
    Valid P sys hist m ∧ obs3ListBytes m = b := by
  change (if h : ∃ m', Valid P sys hist m' ∧ obs3ListBytes m' = b then
    some (Classical.choose h) else none) = some m at h
  split at h
  · next hex =>
    cases h
    exact Classical.choose_spec hex
  · cases h

/-- **A message is parsed from one byte string only.** -/
theorem pinnedGrammar_parse_inj (hist : List RawMsg) (b b' : ByteArray) (m : RawMsg)
    (h : (pinnedGrammar P key sys).parse hist b = some m)
    (h' : (pinnedGrammar P key sys).parse hist b' = some m) : b = b' :=
  (pinnedGrammar_parse_spec key h).2.symm.trans (pinnedGrammar_parse_spec key h').2

theorem eq_nil_of_obs3ListBytes_empty {m : RawMsg} (h : obs3ListBytes m = ByteArray.empty) :
    m = [] := by
  cases m with
  | nil => rfl
  | cons o m =>
    have hs := congrArg ByteArray.size h
    rw [size_obs3ListBytes, List.map_cons, kindsWidth_cons] at hs
    have : 0 < kindWidth (obs3Kind o) := by
      unfold kindWidth; split_ifs <;> omega
    simp only [ByteArray.size_empty] at hs
    omega

/-- **No round after the first is empty.** -/
theorem pinnedGrammar_parse_empty (hist : List RawMsg) (hne : hist ≠ []) :
    (pinnedGrammar P key sys).parse hist ByteArray.empty = none := by
  cases hp : (pinnedGrammar P key sys).parse hist ByteArray.empty with
  | none => rfl
  | some m =>
    exfalso
    obtain ⟨hv, hb⟩ := pinnedGrammar_parse_spec key hp
    obtain rfl := eq_nil_of_obs3ListBytes_empty hb
    have hl : hist.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
    unfold Valid at hv
    simp only [hl, ↓reduceIte, List.map_nil] at hv
    exact kindsAt_nil _ hv

end Grammar

end Cryptix.CertiFRI.P3.PinnedWalk
