import Cryptix.CertiFRI.P3.Wire

/-!
# Round trips of the claims, messages and key codecs

The decoders of the public claims, of the batch messages and of the verifying
key fix the statement the byte-level verifier (`Cryptix/CertiFRI/P3/VerifyBytes.lean`)
checks a proof against, so they are specified here: each reads back what its encoder writes.

* `decodeClaims_encodeClaims`: `decodeClaims (encodeClaims cs) = some cs` for
  every list of claims whose lengths fit a `u64`.
* `decodeMessages_encodeMessages`: `decodeMessages (encodeMessages ms) = some ms`
  for every list of batch messages whose lengths fit a `u64`.
* `decodeKey_encodeKey`: `decodeKey (encodeKey k) = some k` for every key whose
  fields fit their wire widths (`Key.WireOk`) and that passes the checks of a
  key (`Key.check`).

The proofs go through one lemma per decoder of the form `Inverts p enc ok`:
`p` reads `enc x` back from the front of any byte list, for `x` satisfying
`ok`.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

variable {α β : Type}

/-! ## Decoders that invert encoders -/

/-- `p` reads back what `enc` writes, for values satisfying `ok`, whatever bytes
follow. -/
def Inverts (p : Decoder α) (enc : α → List UInt8) (ok : α → Prop) : Prop :=
  ∀ x, ok x → ∀ rest, p (enc x ++ rest) = some (x, rest)

theorem bind_apply (p : Decoder α) (f : α → Decoder β) (bs : List UInt8) :
    (p >>= f) bs = (match p bs with
      | some (a, rest) => f a rest
      | none => none) := rfl

theorem pure_apply (a : α) (bs : List UInt8) : (pure a : Decoder α) bs = some (a, bs) := rfl

/-- Reading an encoded value, then continuing. -/
theorem bind_enc {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop} (hp : Inverts p enc ok)
    {x : α} (hx : ok x) (f : α → Decoder β) (rest : List UInt8) :
    (p >>= f) (enc x ++ rest) = f x rest := by
  rw [bind_apply, hp x hx rest]

theorem ensure_true_bind (f : Unit → Decoder β) (bs : List UInt8) :
    (ensure true >>= f) bs = f () bs := rfl

theorem runList_of {p : Decoder α} {bs : List UInt8} {x : α} (h : p (bs ++ []) = some (x, [])) :
    runList p bs = some x := by
  rw [List.append_nil] at h
  simp only [runList, h]

theorem run_mk {p : Decoder α} {bs : List UInt8} {x : α} (h : p (bs ++ []) = some (x, [])) :
    run p ⟨bs.toArray⟩ = some x := by
  simp only [run]
  exact runList_of h

/-! ## Integers -/

theorem uLE_encLE : ∀ (k n : Nat), n < 256 ^ k → ∀ rest : List UInt8,
    uLE k (encLE k n ++ rest) = some (n, rest)
  | 0, n, h, rest => by
    have : n = 0 := by simp at h; omega
    subst this
    rfl
  | k + 1, n, h, rest => by
    have h' : n / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at h
      omega
    have ih := uLE_encLE k (n / 256) h' rest
    unfold uLE at ih
    show uLEAux (k + 1) (UInt8.ofNat n :: (encLE k (n / 256) ++ rest)) = some (n, rest)
    simp only [uLEAux, ih, UInt8.toNat_ofNat', Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem u8_inverts : Inverts u8 encU8 (· < 256) :=
  fun n h rest => uLE_encLE 1 n (by simpa using h) rest

theorem u16_inverts : Inverts u16 encU16 (· < 65536) :=
  fun n h rest => uLE_encLE 2 n (by simpa using h) rest

theorem u32_inverts : Inverts u32 encU32 (· < 4294967296) :=
  fun n h rest => uLE_encLE 4 n (by simpa using h) rest

theorem u64_inverts : Inverts u64 encU64 (· < 18446744073709551616) :=
  fun n h rest => uLE_encLE 8 n (by simpa using h) rest

/-! ## Field elements and digests -/

theorem feltOfNat?_val (a : Goldilocks) : feltOfNat? a.val.toNat = some a := by
  have hlt : a.val.toNat < Goldilocks.order := Goldilocks.toNat_lt_order a
  simp only [feltOfNat?, hlt, ↓reduceIte, UInt64.ofNat_toNat, Goldilocks.ofCanonical?,
    a.canonical, ↓reduceDIte]

theorem felt_inverts : Inverts felt encFelt (fun _ => True) := by
  intro a _ rest
  simp only [felt, encFelt, bind_enc u64_inverts (UInt64.toNat_lt a.val), feltOfNat?_val]
  rfl

theorem ext3_inverts : Inverts ext3 encExt3 (fun _ => True) := by
  intro e _ rest
  simp only [ext3, encExt3, List.append_assoc, bind_enc felt_inverts trivial]
  rfl

theorem digest_inverts : Inverts digest encDigest (fun _ => True) := by
  intro d _ rest
  simp only [digest, encDigest, List.append_assoc,
    bind_enc u32_inverts (UInt32.toNat_lt d.w0), bind_enc u32_inverts (UInt32.toNat_lt d.w1),
    bind_enc u32_inverts (UInt32.toNat_lt d.w2), bind_enc u32_inverts (UInt32.toNat_lt d.w3),
    bind_enc u32_inverts (UInt32.toNat_lt d.w4), bind_enc u32_inverts (UInt32.toNat_lt d.w5),
    bind_enc u32_inverts (UInt32.toNat_lt d.w6), bind_enc u32_inverts (UInt32.toNat_lt d.w7),
    UInt32.ofNat_toNat]
  rfl

/-! ## Sequences -/

theorem manyAux_encMany {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) :
    ∀ (l : List α) (acc : Array α), (∀ x ∈ l, ok x) → ∀ rest : List UInt8,
      manyAux p l.length acc (l.flatMap enc ++ rest) = some (acc ++ l.toArray, rest)
  | [], acc, _, rest => by simp [manyAux]
  | x :: l, acc, h, rest => by
    have hx : ok x := h x List.mem_cons_self
    have hl : ∀ y ∈ l, ok y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, manyAux, hp x hx,
      manyAux_encMany hp l (acc.push x) hl rest, Option.some.injEq, Prod.mk.injEq, and_true]
    simp

theorem many_encMany {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) {xs : Array α} (hxs : ∀ x ∈ xs, ok x) {n : Nat} (hn : n = xs.size)
    (rest : List UInt8) : many p n (encMany enc xs ++ rest) = some (xs, rest) := by
  subst hn
  have h := manyAux_encMany hp xs.toList #[] (fun x hx => hxs x (Array.mem_toList_iff.mp hx)) rest
  simp only [Array.length_toList, Array.toArray_toList, Array.empty_append] at h
  exact h

/-- Reading a sequence of encoded values, then continuing. -/
theorem bind_many {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) {xs : Array α} (hxs : ∀ x ∈ xs, ok x) {n : Nat} (hn : n = xs.size)
    (f : Array α → Decoder β) (rest : List UInt8) :
    (many p n >>= f) (encMany enc xs ++ rest) = f xs rest := by
  rw [bind_apply, many_encMany hp hxs hn rest]

theorem vec_inverts {p : Decoder α} {enc : α → List UInt8} {ok : α → Prop}
    (hp : Inverts p enc ok) :
    Inverts (vec p) (encVec enc) (fun xs => xs.size < 18446744073709551616 ∧ ∀ x ∈ xs, ok x) := by
  intro xs h rest
  simp only [vec, encVec, List.append_assoc, bind_enc u64_inverts h.1]
  exact many_encMany hp h.2 rfl rest

/-! ## Claims -/

/-- The claims fit the wire format: the number of claims and the length of
each fit a `u64`. -/
def ClaimsWireOk (cs : Array (Array Goldilocks)) : Prop :=
  cs.size < 18446744073709551616 ∧ ∀ c ∈ cs, c.size < 18446744073709551616

theorem claims_inverts : Inverts claims encClaims ClaimsWireOk := by
  intro cs h rest
  exact vec_inverts (vec_inverts felt_inverts) cs
    ⟨h.1, fun c hc => ⟨h.2 c hc, fun _ _ => trivial⟩⟩ rest

/-- **The claims decoder reads back the claims encoder.** -/
theorem decodeClaims_encodeClaims (cs : Array (Array Goldilocks)) (h : ClaimsWireOk cs) :
    decodeClaims (encodeClaims cs) = some cs :=
  run_mk (claims_inverts cs h [])

/-- **Injectivity of canonical framed `Wire.encodeClaims`:**
Distinct `ClaimsWireOk` claim tables (including distinct row-splits or empty rows)
always produce distinct canonical bincode byte arrays. -/
theorem encodeClaims_injective {cs1 cs2 : Array (Array Goldilocks)}
    (h1 : ClaimsWireOk cs1) (h2 : ClaimsWireOk cs2)
    (heq : encodeClaims cs1 = encodeClaims cs2) : cs1 = cs2 := by
  have h := congrArg decodeClaims heq
  rw [decodeClaims_encodeClaims cs1 h1, decodeClaims_encodeClaims cs2 h2] at h
  exact Option.some.inj h

/-- List-level injectivity of `Wire.encClaims` on `ClaimsWireOk` claim tables. -/
theorem encClaims_injective {cs1 cs2 : Array (Array Goldilocks)}
    (h1 : ClaimsWireOk cs1) (h2 : ClaimsWireOk cs2)
    (heq : encClaims cs1 = encClaims cs2) : cs1 = cs2 :=
  encodeClaims_injective h1 h2 (by unfold encodeClaims; rw [heq])

/-! ## Batch messages -/

/-- A batch message fits the wire format: its number of arguments fits a
`u64`. -/
def MessageWireOk (m : BatchMessage Goldilocks) : Prop :=
  m.args.size < 18446744073709551616

theorem batchMessage_inverts : Inverts batchMessage encBatchMessage MessageWireOk := by
  intro m h rest
  simp only [batchMessage, encBatchMessage, List.append_assoc,
    bind_enc (vec_inverts felt_inverts) ⟨h, fun _ _ => trivial⟩, bind_enc felt_inverts trivial]
  rfl

/-- The batch messages fit the wire format: their number, and the number of
arguments of each, fit a `u64`. -/
def MessagesWireOk (ms : Array (BatchMessage Goldilocks)) : Prop :=
  ms.size < 18446744073709551616 ∧ ∀ m ∈ ms, MessageWireOk m

theorem messages_inverts : Inverts messages encMessages MessagesWireOk :=
  fun ms h rest => vec_inverts batchMessage_inverts ms h rest

/-- **The messages decoder reads back the messages encoder.** -/
theorem decodeMessages_encodeMessages (ms : Array (BatchMessage Goldilocks))
    (h : MessagesWireOk ms) : decodeMessages (encodeMessages ms) = some ms :=
  run_mk (messages_inverts ms h [])

/-! ## Keys -/

/-- A node fits the wire format: operands and columns fit a `u16`, a public
value index a byte. -/
def NodeWireOk : Node Goldilocks → Prop
  | .const _ => True
  | .var c => c.index < 65536
  | .pub i => i < 256
  | .isFirstRow => True
  | .isLastRow => True
  | .isTransition => True
  | .add a b => a < 65536 ∧ b < 65536
  | .sub a b => a < 65536 ∧ b < 65536
  | .mul a b => a < 65536 ∧ b < 65536
  | .neg a => a < 65536

theorem node_inverts : Inverts node encNode NodeWireOk := by
  intro nd h rest
  cases nd with
  | const a =>
    by_cases hs : a.val.toNat < 65536
    · simp only [node, encNode, hs, ↓reduceIte, List.append_assoc,
        bind_enc u8_inverts (show (0 : Nat) < 256 by decide), bind_enc u16_inverts hs,
        feltOfNat?_val]
      rfl
    · simp only [node, encNode, hs, ↓reduceIte, List.append_assoc, Nat.one_ne_zero,
        bind_enc u8_inverts (show (1 : Nat) < 256 by decide),
        bind_enc u64_inverts (UInt64.toNat_lt a.val), feltOfNat?_val]
      rfl
  | var c =>
    obtain ⟨src, nxt, idx⟩ := c
    have hidx : idx < 65536 := h
    cases src <;> cases nxt <;>
      simp only [encNode, sourceCode, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd,
        Nat.reduceMul] <;>
      simp only [node, sourceOfCode, List.append_assoc, ↓reduceIte, Nat.reduceSub, Nat.reduceDiv,
        Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, Nat.reduceBEq,
        bind_enc u8_inverts (show (10 : Nat) < 256 by decide),
        bind_enc u8_inverts (show (11 : Nat) < 256 by decide),
        bind_enc u8_inverts (show (12 : Nat) < 256 by decide),
        bind_enc u8_inverts (show (13 : Nat) < 256 by decide),
        bind_enc u8_inverts (show (14 : Nat) < 256 by decide),
        bind_enc u8_inverts (show (15 : Nat) < 256 by decide),
        bind_enc u16_inverts hidx] <;> rfl
  | pub i =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true, List.append_assoc,
      bind_enc u8_inverts (show (2 : Nat) < 256 by decide),
      bind_enc u8_inverts (show i < 256 from h)]
    rfl
  | isFirstRow =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true,
      bind_enc u8_inverts (show (3 : Nat) < 256 by decide)]
    rfl
  | isLastRow =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true,
      bind_enc u8_inverts (show (4 : Nat) < 256 by decide)]
    rfl
  | isTransition =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true,
      bind_enc u8_inverts (show (5 : Nat) < 256 by decide)]
    rfl
  | add a b =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true, List.append_assoc,
      bind_enc u8_inverts (show (6 : Nat) < 256 by decide),
      bind_enc u16_inverts (show a < 65536 from h.1),
      bind_enc u16_inverts (show b < 65536 from h.2)]
    rfl
  | sub a b =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true, List.append_assoc,
      bind_enc u8_inverts (show (7 : Nat) < 256 by decide),
      bind_enc u16_inverts (show a < 65536 from h.1),
      bind_enc u16_inverts (show b < 65536 from h.2)]
    rfl
  | mul a b =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true, List.append_assoc,
      bind_enc u8_inverts (show (8 : Nat) < 256 by decide),
      bind_enc u16_inverts (show a < 65536 from h.1),
      bind_enc u16_inverts (show b < 65536 from h.2)]
    rfl
  | neg a =>
    simp only [node, encNode, Nat.reduceEqDiff, ite_false, ite_true, List.append_assoc,
      bind_enc u8_inverts (show (9 : Nat) < 256 by decide),
      bind_enc u16_inverts (show a < 65536 from h)]
    rfl

/-- A lookup fits the wire format: its node ids and its argument count fit a
`u16`. -/
def LookupWireOk (l : Lookup) : Prop :=
  l.multiplicity < 65536 ∧ l.args.size < 65536 ∧ ∀ a ∈ l.args, a < 65536

theorem lookup_inverts : Inverts lookup encLookup LookupWireOk := by
  intro l h rest
  simp only [lookup, encLookup, List.append_assoc, bind_enc u16_inverts h.1,
    bind_enc u16_inverts h.2.1, bind_many u16_inverts h.2.2 rfl]
  rfl

/-- A circuit record fits the wire format: every field fits its width, and so
do the nodes, the roots and the lookups and their counts. -/
structure KeyCircuit.WireOk (c : KeyCircuit) : Prop where
  mainWidth : c.mainWidth < 65536
  preprocessedWidth : c.preprocessedWidth < 65536
  preprocessedHeight : c.preprocessedHeight < 4294967296
  maxConstraintDegree : c.maxConstraintDegree < 65536
  lookupGroupSize : c.lookupGroupSize < 256
  lookupPrefixLen : c.lookupPrefixLen < 65536
  nodes_size : c.graph.nodes.size < 65536
  nodes : ∀ n ∈ c.graph.nodes, NodeWireOk n
  zeros_size : c.graph.zeros.size < 65536
  zeros : ∀ z ∈ c.graph.zeros, z < 65536
  lookups_size : c.graph.lookups.size < 65536
  lookups : ∀ l ∈ c.graph.lookups, LookupWireOk l

theorem keyCircuit_inverts : Inverts keyCircuit encKeyCircuit KeyCircuit.WireOk := by
  intro c h rest
  simp only [keyCircuit, encKeyCircuit, List.append_assoc,
    bind_enc u16_inverts h.mainWidth, bind_enc u16_inverts h.preprocessedWidth,
    bind_enc u32_inverts h.preprocessedHeight, bind_enc u16_inverts h.maxConstraintDegree,
    bind_enc u8_inverts h.lookupGroupSize, bind_enc u16_inverts h.nodes_size,
    bind_enc u16_inverts h.lookupPrefixLen, bind_many node_inverts h.nodes rfl,
    bind_enc u16_inverts h.zeros_size, bind_many u16_inverts h.zeros rfl,
    bind_enc u16_inverts h.lookups_size, bind_many lookup_inverts h.lookups rfl]
  rfl

theorem flag16_inverts : Inverts flag16 encFlag16 (fun _ => True) := by
  intro b _ rest
  cases b
  · simp only [flag16, encFlag16, Bool.false_eq_true, ↓reduceIte,
      bind_enc u16_inverts (show (0 : Nat) < 65536 by decide)]
    rfl
  · simp only [flag16, encFlag16, ↓reduceIte, Nat.one_ne_zero,
      bind_enc u16_inverts (show (1 : Nat) < 65536 by decide)]
    rfl

/-- The numeric parameters of a key fit a `u16` each. -/
structure KeyParams.WireOk (p : KeyParams) : Prop where
  logBlowup : p.logBlowup < 65536
  capHeight : p.capHeight < 65536
  logFinalPolyLen : p.logFinalPolyLen < 65536
  maxLogArity : p.maxLogArity < 65536
  numQueries : p.numQueries < 65536
  commitPowBits : p.commitPowBits < 65536
  queryPowBits : p.queryPowBits < 65536

theorem keyParams_inverts : Inverts keyParams encKeyParams KeyParams.WireOk := by
  intro p h rest
  simp only [keyParams, encKeyParams, List.append_assoc,
    bind_enc u16_inverts h.logBlowup, bind_enc u16_inverts h.capHeight,
    bind_enc u16_inverts h.logFinalPolyLen, bind_enc u16_inverts h.maxLogArity,
    bind_enc u16_inverts h.numQueries, bind_enc u16_inverts h.commitPowBits,
    bind_enc u16_inverts h.queryPowBits, bind_enc flag16_inverts trivial]
  rfl

theorem keyCommit_inverts :
    Inverts keyCommit encKeyCommit (fun o => ∀ cap, o = some cap → cap.size < 65536) := by
  intro o h rest
  cases o with
  | none =>
    simp only [keyCommit, encKeyCommit, bind_enc u8_inverts (show (0 : Nat) < 256 by decide),
      ↓reduceIte]
    rfl
  | some cap =>
    have hs : cap.size < 65536 := h cap rfl
    simp only [keyCommit, encKeyCommit, List.append_assoc, Nat.one_ne_zero, ↓reduceIte,
      bind_enc u8_inverts (show (1 : Nat) < 256 by decide), bind_enc u16_inverts hs,
      bind_many digest_inverts (fun _ _ => trivial) rfl]
    rfl

theorem prepIndex_inverts :
    Inverts prepIndex encPrepIndex (fun o => ∀ i, o = some i → i < 65535) := by
  intro o h rest
  cases o with
  | none =>
    simp only [prepIndex, encPrepIndex, bind_enc u16_inverts (show (65535 : Nat) < 65536 by decide),
      ↓reduceIte]
    rfl
  | some i =>
    have hi : i < 65535 := h i rfl
    have hne : i ≠ 65535 := Nat.ne_of_lt hi
    simp only [prepIndex, encPrepIndex, bind_enc u16_inverts (show i < 65536 by omega), hne,
      ↓reduceIte]
    rfl

/-- A key fits the wire format: the parameters, the circuit count and every
circuit record fit their widths, the commitment has fewer than `2 ^ 16` roots,
there is one preprocessed index per circuit, and no index is the sentinel
`0xFFFF`. -/
structure Key.WireOk (k : Key) : Prop where
  params : k.params.WireOk
  circuits_size : k.circuits.size < 65536
  circuits : ∀ c ∈ k.circuits, c.WireOk
  commit : ∀ cap, k.preprocessedCommit = some cap → cap.size < 65536
  indices_size : k.preprocessedIndices.size = k.circuits.size
  indices : ∀ i, some i ∈ k.preprocessedIndices → i < 65535

theorem key_inverts : Inverts key encKey Key.WireOk := by
  intro k h rest
  have hidx : ∀ o ∈ k.preprocessedIndices, ∀ i, o = some i → i < 65535 := by
    intro o ho i hi
    subst hi
    exact h.indices i ho
  simp only [key, encKey, List.append_assoc,
    bind_enc u16_inverts (show keyVersion < 65536 by decide),
    bind_enc u16_inverts (show (3 : Nat) < 65536 by decide),
    bind_enc u16_inverts (show (1 : Nat) < 65536 by decide),
    beq_self_eq_true, ensure_true_bind,
    bind_enc digest_inverts trivial, bind_enc keyParams_inverts h.params,
    bind_enc u16_inverts h.circuits_size, bind_many keyCircuit_inverts h.circuits rfl,
    bind_enc keyCommit_inverts h.commit, bind_many prepIndex_inverts hidx h.indices_size.symm]
  rfl

/-- **The key decoder reads back the key encoder**, for a key that fits the
wire format and passes the checks of a key. -/
theorem decodeKey_encodeKey (k : Key) (hw : k.WireOk) (hc : k.check = true) :
    decodeKey (encodeKey k) = some k := by
  simp only [decodeKey, encodeKey, run_mk (key_inverts k hw []), hc, ↓reduceIte]

/-! ## The executable check of the wire widths -/

theorem nodeWireOk_spec {n : Node Goldilocks} (h : nodeWireOk n = true) : NodeWireOk n := by
  cases n <;> simp_all [nodeWireOk, NodeWireOk]

theorem lookupWireOk_spec {l : Lookup} (h : lookupWireOk l = true) : LookupWireOk l := by
  simp only [lookupWireOk, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem, and_assoc] at h
  exact h

theorem KeyCircuit.wireOk_spec {c : KeyCircuit} (h : c.wireOk = true) : c.WireOk := by
  simp only [KeyCircuit.wireOk, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem, and_assoc] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun n hn => nodeWireOk_spec (h₈ n hn), h₉, h₁₀, h₁₁,
    fun l hl => lookupWireOk_spec (h₁₂ l hl)⟩

theorem KeyParams.wireOk_spec {p : KeyParams} (h : p.wireOk = true) : p.WireOk := by
  simp only [KeyParams.wireOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- **The executable check of the wire widths implies `Key.WireOk`.** -/
theorem Key.wireOk_spec {k : Key} (h : k.wireOk = true) : k.WireOk := by
  simp only [Key.wireOk, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem, and_assoc] at h
  obtain ⟨hp, hs, hc, hcap, hn, hi⟩ := h
  refine ⟨KeyParams.wireOk_spec hp, hs, fun c hc' => KeyCircuit.wireOk_spec (hc c hc'), ?_, hn,
    fun i hmem => by simpa using hi _ hmem⟩
  intro cap hcap'
  rw [hcap'] at hcap
  simpa using hcap

end Cryptix.CertiFRI.P3.Wire
