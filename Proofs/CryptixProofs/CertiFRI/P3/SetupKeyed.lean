import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed

/-!
# Keyed experiments after an arbitrary setup

The keyed theorems (`keyedAdversary`) bound the experiment whose first step is the generation of
the key from its fixed traces `T`. A composition with several keys generates some key after other
oracle queries. This file states the keyed bounds for every byte-level adversary `B` whose runs
end with a log that determines the commitment: every oracle agreeing with the final log hashes
`T` to the key's commitment `key k`, `k` the first component of the adversary's output
(`RootsTo`). The adversary of every keyed theorem has this property
(`rootsTo_keyedAdversary`), and so does every adversary that runs an arbitrary setup, then the key
generation, then the adversary proper (`rootsTo_setupKeyedAdversary`).

The commitment is read off the log by consistency: an oracle agreeing with the log agrees with the
answers of the key generation's queries, whether they were asked for the first time by the key
generation or already by the setup. No freshness of the key generation's queries is needed, and
no probability term for collisions between the setup's queries and the key generation's: both
are queries of the byte-level adversary, and the hybrid losses of the keyed theorems already count
every query of the byte-level adversary.

## Main definitions

* `RootIs sys T l d`: every oracle agreeing with `l` hashes `T` to `d`.
* `RootsTo sys T key B`: every run of `B` from the empty log ends with a log `l` and an output
  `(k, a)` with `RootIs sys T l (key k)`.
* `afterSetup gen adv`, `pairSetup setup gen`: a computation `gen` producing a key, then the
  adversary on its result; a setup followed by `gen`.
* `setupKeyedAdversary setup k₀ sys T adv`: the setup, then the key generation for `T`, then the
  adversary on the setup's output and the bytes of the generated key.
* `KeyedFamilyBound sys T verifyM att Ev κ`: the shape of a keyed bound for every adversary with
  `RootsTo`: in the experiment of `verifyM` on the attempt `att (key k) (output a)`, the event
  `Ev (key k) (output a) l` on the final log `l` has probability at most `κ M`, `M` the query bound
  of the byte-level adversary.

## Main results

* `KeyedFamilyBound.keyed`: the keyed form, the adversary `keyedAdversary k₀ sys T adv` with at
  most `Q` queries, at `κ (N_T + Q)`, `N_T = fixedRootQueries`.
* `KeyedFamilyBound.afterGen`: every key-producing computation `gen` with at most `N_G` queries
  whose runs determine the commitment, then the adversary on the key, at `κ (N_G + Q)`.
* `KeyedFamilyBound.setup`: an arbitrary setup with at most `N_S` queries, then the key
  generation for `T`, then the adversary on the setup's output and the key, at
  `κ (N_T + (N_S + Q))`: the setup's queries are charged as adversary queries.
* `KeyedFamilyBound.twoKey`: the setup is the key generation for other fixed traces `T'`, at
  `κ (N_T + (N_T' + Q))`.
* `KeyedFamilyBound.mono`: weakening the event and the bound.
-/

namespace Cryptix.CertiFRI.P3.SetupKeyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink Cryptix.CertiFRI.P3.Wire GoldilocksExt3 ByteLinkPinnedFixed

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-! ## Logs that determine the commitment -/

/-- Every oracle agreeing with the log `l` hashes the fixed traces `T` to `d`. -/
def RootIs (l : Log ByteAns) (d : Digest) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d

/-- Every run of the byte-level adversary `B` from the empty log ends with an output `(k, a)` and
a log that determines the commitment `key k`. -/
def RootsTo {K A : Type} (key : K → Digest) (B : OracleComp ByteAns (K × A)) : Prop :=
  ∀ out l, Outcome B [] out l → RootIs sys T l (key out.1)

/-- Every run of the key-producing computation `gen` from the empty log ends with a key `k` and a
log that determines the commitment `key k`. -/
def GenRoots {K : Type} (key : K → Digest) (gen : OracleComp ByteAns K) : Prop :=
  ∀ k l, Outcome gen [] k l → RootIs sys T l (key k)

variable {sys T}

theorem RootIs.of_prefix {l l' : Log ByteAns} {d : Digest} (h : RootIs sys T l d)
    (hl : l <+: l') : RootIs sys T l' d :=
  fun G hG => h G fun x y hxy => hG x y (dlookup_of_prefix hxy hl)

/-- **After the experiment of an adversary with `RootsTo`, every oracle agreeing with the final
log hashes the fixed traces to the commitment of the adversary's key.** -/
theorem rootIs_of_byteExperiment {K A Att : Type} {key : K → Digest}
    {B : OracleComp ByteAns (K × A)} (hB : RootsTo sys T key B)
    {verifyM : Att → OracleComp ByteAns Bool} {attempt : K × A → Att} {out : (K × A) × Bool}
    {l : Log ByteAns} (h : Outcome (byteExperiment verifyM B attempt) [] out l) :
    RootIs sys T l (key out.1.1) := by
  unfold byteExperiment at h
  obtain ⟨a, l₁, ha, h₂⟩ := outcome_bind.mp h
  obtain ⟨b, l₂, -, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := outcome_pure.mp h₃
  exact (hB a l₁ ha).of_prefix h₂.prefix

/-! ## Setups -/

/-- The key-producing computation `gen`, then the adversary on its result, returning both. -/
def afterSetup {K A : Type} (gen : OracleComp ByteAns K) (adv : K → OracleComp ByteAns A) :
    OracleComp ByteAns (K × A) :=
  gen.bind fun k => (adv k).bind fun a => .pure (k, a)

/-- The setup, then `gen`, returning both results. -/
def pairSetup {S K : Type} (setup : OracleComp ByteAns S) (gen : OracleComp ByteAns K) :
    OracleComp ByteAns (S × K) :=
  setup.bind fun s => gen.bind fun k => .pure (s, k)

/-- **An arbitrary setup, then the key generation for `T`, then the adversary** on the setup's
output and the bytes of the key `keyWith k₀ d` generated from `T`. -/
noncomputable def setupKeyedAdversary {S A : Type} (setup : OracleComp ByteAns S) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (adv : S → ByteArray → OracleComp ByteAns A) : OracleComp ByteAns ((S × Digest) × A) :=
  afterSetup (pairSetup setup (keygenRoot sys T)) fun k => adv k.1 (encodeKey (keyWith k₀ k.2))

theorem queryBound_bind_pure {α β : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) (f : α → β) : (c.bind fun a => .pure (f a)).QueryBound Q := by
  simpa using hc.bind (m := 0) fun a => queryBound_pure (f a) 0

theorem queryBound_afterSetup {K A : Type} {gen : OracleComp ByteAns K} {NG Q : ℕ}
    (hg : gen.QueryBound NG) {adv : K → OracleComp ByteAns A} (hA : ∀ k, (adv k).QueryBound Q) :
    (afterSetup gen adv).QueryBound (NG + Q) :=
  hg.bind fun k => queryBound_bind_pure (hA k) _

theorem queryBound_pairSetup {S K : Type} {setup : OracleComp ByteAns S}
    {gen : OracleComp ByteAns K} {NS NG : ℕ} (hS : setup.QueryBound NS)
    (hg : gen.QueryBound NG) : (pairSetup setup gen).QueryBound (NS + NG) :=
  hS.bind fun _ => queryBound_bind_pure hg _

theorem rootsTo_afterSetup {K A : Type} {key : K → Digest} {gen : OracleComp ByteAns K}
    (hg : GenRoots sys T key gen) (adv : K → OracleComp ByteAns A) :
    RootsTo sys T key (afterSetup gen adv) := by
  intro out l h
  obtain ⟨k, l₁, hk, h₂⟩ := outcome_bind.mp h
  obtain ⟨a, l₂, -, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := outcome_pure.mp h₃
  exact (hg k l₁ hk).of_prefix h₂.prefix

/-- The key generation, run from any log, ends with a log that determines its root. -/
theorem rootIs_keygenRoot {l₀ l : Log ByteAns} {d : Digest}
    (h : Outcome (keygenRoot sys T) l₀ d l) : RootIs sys T l d :=
  (outcome_byteMerkleRoot h).1

theorem genRoots_keygenRoot : GenRoots sys T (fun d => d) (keygenRoot sys T) :=
  fun _ _ h => rootIs_keygenRoot h

/-- **A setup followed by the key generation determines the generated root**, whatever queries
the setup asked. -/
theorem genRoots_pairSetup {S : Type} (setup : OracleComp ByteAns S) :
    GenRoots sys T Prod.snd (pairSetup setup (keygenRoot sys T)) := by
  intro k l h
  obtain ⟨s, l₁, -, h₂⟩ := outcome_bind.mp h
  obtain ⟨d, l₂, hd, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₃
  exact rootIs_keygenRoot hd

theorem keyedAdversary_eq_afterSetup {A : Type} (k₀ : Key) (adv : ByteArray → OracleComp ByteAns A) :
    keyedAdversary k₀ sys T adv =
      afterSetup (keygenRoot sys T) fun d => adv (encodeKey (keyWith k₀ d)) := rfl

theorem rootsTo_keyedAdversary {A : Type} (k₀ : Key) (adv : ByteArray → OracleComp ByteAns A) :
    RootsTo sys T (fun d => d) (keyedAdversary k₀ sys T adv) :=
  rootsTo_afterSetup genRoots_keygenRoot _

theorem rootsTo_setupKeyedAdversary {S A : Type} (setup : OracleComp ByteAns S) (k₀ : Key)
    (adv : S → ByteArray → OracleComp ByteAns A) :
    RootsTo sys T (fun k => k.2) (setupKeyedAdversary setup k₀ sys T adv) :=
  rootsTo_afterSetup (genRoots_pairSetup setup) _

theorem queryBound_setupKeyedAdversary {S A : Type} {setup : OracleComp ByteAns S} {NS Q : ℕ}
    (hS : setup.QueryBound NS) (k₀ : Key) {adv : S → ByteArray → OracleComp ByteAns A}
    (hadv : ∀ s vk, (adv s vk).QueryBound Q) :
    (setupKeyedAdversary setup k₀ sys T adv).QueryBound
      (fixedRootQueries starkModel sys T + (NS + Q)) :=
  (queryBound_afterSetup (queryBound_pairSetup hS (queryBound_keygenRootComp .v6Batch sys T))
    fun _ => hadv _ _).mono (by omega)

/-! ## The shape of a keyed bound for every adversary that determines the commitment -/

variable (sys T)

/-- **A keyed bound for every adversary whose runs determine the commitment.** For every
byte-level adversary `B` with at most `M` queries whose runs end with a log determining the
commitment `key k` of its key `k` (`RootsTo`), and every map `output` to statements: in the
experiment of `verifyM` on the attempt `att (key k) (output a)`, the probability of the event
`Ev (key k) (output a) l` on the final log `l` is at most `κ M`. -/
def KeyedFamilyBound {Att Stmt : Type} (verifyM : Att → OracleComp ByteAns Bool)
    (att : Digest → Stmt → Att) (Ev : Digest → Stmt → Log ByteAns → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (K A : Type) (key : K → Digest) (B : OracleComp ByteAns (K × A)) (M : ℕ), B.QueryBound M →
    RootsTo sys T key B → ∀ output : A → Stmt,
      prob (fun out l => Ev (key out.1.1) (output out.1.2) l)
        (byteExperiment verifyM B fun p => att (key p.1) (output p.2)) [] ≤ κ M

variable {sys T}

namespace KeyedFamilyBound

variable {Att Stmt : Type} {verifyM : Att → OracleComp ByteAns Bool} {att : Digest → Stmt → Att}
  {Ev : Digest → Stmt → Log ByteAns → Prop} {κ : ℕ → ℝ}

/-- Weakening the event and the bound. -/
theorem mono (h : KeyedFamilyBound sys T verifyM att Ev κ) {Ev' : Digest → Stmt → Log ByteAns → Prop}
    {κ' : ℕ → ℝ} (hE : ∀ d st l, Ev' d st l → Ev d st l) (hκ : ∀ M, κ M ≤ κ' M) :
    KeyedFamilyBound sys T verifyM att Ev' κ' :=
  fun K A key B M hB hr output =>
    ((prob_mono (fun _ _ hE' => hE _ _ _ hE') _ _).trans (h K A key B M hB hr output)).trans
      (hκ M)

/-- **The keyed form**: key generation for `T` first, then the adversary on the key's bytes. -/
theorem keyed (h : KeyedFamilyBound sys T verifyM att Ev κ) (k₀ : Key) {A : Type}
    (adv : ByteArray → OracleComp ByteAns A) {Q : ℕ} (hadv : ∀ vk, (adv vk).QueryBound Q)
    (output : A → Stmt) :
    prob (fun out l => Ev out.1.1 (output out.1.2) l)
        (byteExperiment verifyM (keyedAdversary k₀ sys T adv) fun p => att p.1 (output p.2)) [] ≤
      κ (fixedRootQueries starkModel sys T + Q) :=
  h Digest A (fun d => d) _ _ (queryBound_keyedAdversary k₀ sys T hadv)
    (rootsTo_keyedAdversary k₀ adv) output

/-- **After any key-producing computation** `gen` with at most `NG` queries whose runs determine
the commitment `key k`, the adversary on the key. -/
theorem afterGen (h : KeyedFamilyBound sys T verifyM att Ev κ) {K A : Type} {key : K → Digest}
    {gen : OracleComp ByteAns K} {NG : ℕ} (hg : gen.QueryBound NG) (hr : GenRoots sys T key gen)
    (adv : K → OracleComp ByteAns A) {Q : ℕ} (hadv : ∀ k, (adv k).QueryBound Q)
    (output : A → Stmt) :
    prob (fun out l => Ev (key out.1.1) (output out.1.2) l)
        (byteExperiment verifyM (afterSetup gen adv) fun p => att (key p.1) (output p.2)) [] ≤
      κ (NG + Q) :=
  h K A key _ _ (queryBound_afterSetup hg hadv) (rootsTo_afterSetup hr adv) output

/-- **After an arbitrary setup**: a setup with at most `NS` queries, then the key generation for
`T`, then the adversary on the setup's output and the key's bytes, at `κ (N_T + (NS + Q))`. -/
theorem setup (h : KeyedFamilyBound sys T verifyM att Ev κ) (k₀ : Key) {S A : Type}
    {setup : OracleComp ByteAns S} {NS : ℕ} (hS : setup.QueryBound NS)
    (adv : S → ByteArray → OracleComp ByteAns A) {Q : ℕ}
    (hadv : ∀ s vk, (adv s vk).QueryBound Q) (output : A → Stmt) :
    prob (fun out l => Ev out.1.1.2 (output out.1.2) l)
        (byteExperiment verifyM (setupKeyedAdversary setup k₀ sys T adv)
          fun p => att p.1.2 (output p.2)) [] ≤
      κ (fixedRootQueries starkModel sys T + (NS + Q)) :=
  h (S × Digest) A (fun k => k.2) _ _ (queryBound_setupKeyedAdversary hS k₀ hadv)
    (rootsTo_setupKeyedAdversary setup k₀ adv) output

/-- **Two keys**: the key generation for other fixed traces `T'` (another system `sys'`), then the
key generation for `T`, then the adversary on the bytes of the second key, at
`κ (N_T + (N_T' + Q))`. -/
theorem twoKey (h : KeyedFamilyBound sys T verifyM att Ev κ) (k₀ : Key)
    (sys' : System Goldilocks Digest) (T' : FixedTrace Goldilocks) {A : Type}
    (adv : ByteArray → OracleComp ByteAns A) {Q : ℕ} (hadv : ∀ vk, (adv vk).QueryBound Q)
    (output : A → Stmt) :
    prob (fun r l => Ev r.1.1.2 (output r.1.2) l)
        (byteExperiment verifyM
          (afterSetup (pairSetup (keygenRoot sys' T') (keygenRoot sys T))
            fun k => adv (encodeKey (keyWith k₀ k.2)))
          fun p => att p.1.2 (output p.2)) [] ≤
      κ (fixedRootQueries starkModel sys T + (fixedRootQueries starkModel sys' T' + Q)) :=
  h.setup k₀ (queryBound_keygenRootComp .v6Batch sys' T') (fun _ => adv) (fun _ => hadv) output

end KeyedFamilyBound

end Cryptix.CertiFRI.P3.SetupKeyed
