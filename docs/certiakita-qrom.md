# CertiAkita and the 128-bit QROM proof target

**Recommendation.** Start Tier B engineering immediately after Tier A has
a reference-compatible prover and verifier. Target 0.8 for evaluating
Tier B. Put Tier C1 on the 0.8–1.0 research roadmap with a **one-fold
interactive** result as its first milestone. A concrete noninteractive
128-bit result remains open. Keep the proved CertiWHIR results available
under their own hypotheses.

The route letters in the [Ix plan](certiakita-ix-0.7.md) describe what
is being proved. The tiers here describe the assurance for the PCS used
in that route. For example, blinding Route B does not imply Tier B security.

| Tier | Commitment to make | Condition for a stronger label |
| --- | --- | --- |
| A · 0.7 | Native fp128, degree one, explicit Module-SIS and classical random-oracle assumptions. Keep the 100,000-byte ceiling for Ix. | Instantiate the actual schedule, transcript and application theorem. Present the existing single-fold result as functional correctness. |
| B · after A | Prototype the alternative challenge field and schedule, measure size and runtime, and require a checked parameter record. Keep this opt-in and separately versioned. | A theorem with an explicit unproved quantum folding premise remains conditional. The reviewer's 105–135 KB estimate would miss the A/B route cap. Require a separate size decision. |
| C1 · research | Start with one restricted nonterminal and one terminal. Allow a second nonterminal only after bounding the first reduction. | Prove the computational bridge from named assumptions, with concrete costs, then the complete Fiat–Shamir and Ix composition. The 150–250 KB range is a planning estimate. |

No new conjectures is a useful goal. Even if attained, the result
still depends on explicitly named computational and oracle assumptions.
A category label, a challenge width and the output of `#print axioms`
cannot establish a numerical security level.

## The statement to prove

Start with a fixed schedule, one commitment and one evaluation. Pin the
setup expansion, field and ring representations, digit layout, challenge
supports, nonce limits, transcript framing and exact byte verifier.
For a stated class of time-bounded quantum provers, specify a uniform
extractor and the joint distribution relating its output to the accepted
statement. Bound acceptance without a valid extracted decommitment in
that game. Give the extractor's time, queries, memory, failure probability
and any expected-time truncation cost explicitly.

[Akita](https://opencryptology.org/2026/1983/text) Def. 10.21 and
(171–173) concern the decoded commitment grid. Application-level padding
and one-hot semantics require their own evidence. Preserve consistency
across repeated commitments. For the Ix wrapper, the extraction target
ultimately includes accepted inner proof bytes for the *same* expected
claim and pins. The opening theorem alone cannot establish that predicate.

For `N = Q + Nv`, the proposed target curve is `(N / 2^128)^2` over a
declared range of adversary and verifier queries. This curve is one at
the endpoint. Publish a strictly useful subrange and the actual advantage
there. If computational terms are left additive, display them and their
resources separately. Never abbreviate them away in a 128-bit label.

## What an Ix verifier artifact must establish

The release unit is a **verifier and its checked theorem**. A user can
validate that unit once and reuse it for many proofs. For each invocation
the user also checks that the public claim is the intended one. Count any
proof-specific evidence toward the 99,999-byte maximum. Report the
reusable ELF, executable closure and theorem closure sizes separately.

There are two precedents in the 0.7 sources.

- [`exec_qrom_soundness_hop4_v7J_zk_128`](../Proofs/CryptixProofs/CertiWHIR/P3/WhirExt5Sound.lean)
  relates a checked WHIR parameter record, a concrete verifier trace in
  the oracle experiment, and a probability bound. Its event, transcript
  and schedule are WHIR-specific. Changing the inner profile to M22 with
  lower blowup requires a new instantiation.
- In Ix, `Ix/Cert/MultiStark/OuterClaimPinnedSound.lean` exports
  `verifyEp1ClaimCompactPinned_sound_bits_124_ep1`. Its outer binders fit
  the Route D bridge. It reconstructs the statement from stdin and
  exposes any hypotheses inside its conclusion. This is the packaging
  precedent. It makes a different numerical claim.

### Two connected Lean theorems

First prove a security theorem for the fixed deployed profile, independent
of whether anyone presents a proof. Then export a theorem with exactly the
following outer binders. These names describe the proposed interface.

```lean
theorem verifyIxAkitaPinned_sound_qrom_128_ep1
    (bs : ByteArray) (h : verifyIxAkitaPinned bs = true) :
    ∃ claim proof, decodePinnedFrame bs = some (claim, proof) ∧
      encodePinnedFrame claim proof = bs ∧ proof.size < 100000 ∧
      pinnedCert.checkOK = true ∧
      acceptedTrace pinnedProfile (rebuildClaim pinnedPolicy claim) proof ∧
      Qrom128For pinnedProfile pinnedPolicy verifyIxAkitaPinned
```

`proof` includes the complete Ix proof envelope. The caller obtains
`claim` independently and checks equality with the decoded public claim.
`Qrom128For` must unfold to a quantified experiment and a proved inequality.
Never accept it as a hypothesis from the caller. Audit the expanded
conclusion, including computational assumptions, and prove a concrete
honest acceptance witness so that a verifier returning false everywhere
cannot satisfy the release tests. The quantified result applies to the
verifier over fresh experiments. It gives no posterior probability that
a particular accepted proof is true.

1. **Bind the actual execution.** Resolve the route and pinned schedule
   independently of prover input. Prove exact consumption, canonical
   encoding, VK and program checks, and equality of the rebuilt statement
   with the one verified by the reduction. Show that the verifier
   parameterized by the oracle specializes to the executable BLAKE2b-512
   code and that its oracle experiment uses identical framing and control
   flow. Make the random-oracle idealization explicit.
2. **Check the parameter certificate.** Prove that the pinned record
   passes, that each field matches the parameters actually read, and
   that success implies the finite inequalities used by the proof.
   Include setup, rings, distributions, rejection, work, query accounting
   and every reduction loss. Name the exact computational assumptions and
   their resource bounds. The checker can validate the arithmetic and
   parameter identities. The Module-SIS assumption stays explicit even
   when every Lean declaration passes the standard axiom audit.
3. **Prove the right event.** Quantify over allowed quantum strategies,
   initial states, auxiliary registers and adaptive statement choices.
   Prove that acceptance of a false Ix claim is covered by the bounded
   event. For knowledge soundness give the extractor, runtime, joint
   distribution and failure event. Compose the PCS with the
   [AIR and GKR reduction](certiakita-ix-0.7.md#native-air-gkr-and-akita)
   and inner verifier on the same public statement. Include the LogUp
   checks, shift and column batching, and the link between the extracted
   trace and accepted inner bytes. Route B also needs a separate joint-view
   privacy theorem for its exact WHIR hop.
4. **Close the total bound.** Include verifier queries in `Nv` and all
   adversary queries in `Q`. Prove a useful range and the total curve
   above, accounting for shared-oracle composition and every computational
   term at the resources of the reduction. At `Q + Nv = 2^64` the
   curve gives `2^-128`. At `2^128` it gives one. If the result carries
   an extra advantage term, print it with the result. A separate
   arithmetic check or a conditional bound with unspecified slack leaves
   the certification gate open.

### Independent validation

Publish the Mode `0x03` stdin ELF with embedded certificate, `bin.ixe`
and `thm.ixe`. Independently authenticate the expected target, environment
root, B2M16 digest of the anonymous theorem envelope and theorem address.
In Ix 0.7 each is 64 bytes. The `Address.blake3Pure` compatibility name
in the Route D theorem resolves to `Address.b2m16Pure` on this branch.
Review the statement at that address and its complete binder inventory.
Reject unreviewed pins supplied alongside the artifact. Check the Lean
kernel replay, standard axioms, and reachable primitives. Exercise both
success and rejection using the same stdin bytes in Lean and the ELF.

From the matching IxCC checkout, the final independent check is

```sh
lake env lean --run tools/VerifyRouteD.lean --max-total-bytes 167772160 \
  "$elf" "$bin" "$thm" \
  "$target" "$envRoot" "$thmDigest" "$theorem"
```

The explicit limit is for the checked binary environment, independent of
the 100,000-byte proof cap. Require exit zero. Route D connects a modeled
successful execution printing `#1` to the theorem's conclusion on those exact stdin
bytes. A closure-only run exits 5 on success. It omits the executable
and ABI checks. Include negative controls for each pin, altered executable
or closure bytes, wrong VK and claim, cross-profile replay and trailing
proof bytes. A theorem about canonical parsing alone cannot authorize a
security label.

## Best literature match

The closest starting point is Cini, Malavolta, Nguyen and Wee,
[Polynomial Commitments from Lattices, Appendix B, Theorem 5](https://opencryptology.org/2024/281/versions/20260428T172000Z.pdf#page=47).
It addresses the **interactive** problem with coordinate-wise challenges.
The theorem requires a recursive relation, coordinate-wise special
soundness and last-round collapsing at every truncation. It carries
inverse-polynomial slack, and extraction time depends on the accuracy
parameter. The appendix also treats correlated challenges and the
noninteractive transformation separately.

| Question | What to establish for Akita |
| --- | --- |
| Can each round be truncated? | Instantiate Definitions 7, 9 and 10 on the genuine transition and witness relation. Include the terminal. Map product challenges, heterogeneous coordinates, nonces and rejection to the required distribution. |
| Does coordinate-wise extraction apply? | Match Prop. 10.29, Def. 10.30 and Thm. 10.31. Each coordinate needs a pair differing only there, with valid descendants. A common anchor and its neighbors would suffice if the other conditions hold. Account for the computational alternative in the paper's conclusion. |
| What must collapse? | State the measurement game for the entire accepted response of each truncated protocol with adversarial side information. Include inner images, both compression paths, quotient digits and any setup prefixes read from the same seed. Prove the relevant joint-distribution reduction. A result about a single independently sampled matrix cannot simply be substituted. |
| Is the extractor concrete? | Carry the accuracy cost, per-level calls, state restoration, persistence and approximation errors through a finite instance. Appendix B.5 needs a simulation argument for correlated queries. The classical tree size is only one input. |
| How does Fiat–Shamir enter? | Count all sequential hash-dependent challenge stages, including sum-checks. Prove the actual verifier's oracle program has the required type and query bound. A special composition theorem is necessary to treat a whole segment as one round. |

[Lai, Malavolta and Spooner](https://eprint.iacr.org/2022/889.pdf) give
a related many-round interactive route. [Lombardi, Ma and Spooner](https://arxiv.org/abs/2111.12257)
study state-preserving extraction and simulation in a different setting.
Record the precise theorem and runtime model each time. The shared
abbreviation LMS22 is ambiguous.

For the noninteractive step, [Don, Fehr and Majenz](https://arxiv.org/abs/2003.05207)
give a multi-round measure-and-reprogram theorem with losses depending
on sequential challenge depth. Derive its exact hypotheses and bound
for the candidate transcript **before** implementing a large quantum
rewinding library. [Don et al., Theorem 4.2](https://arxiv.org/pdf/2202.13730#page=16)
concerns a hash-based commit-and-open interface. It does not directly
make arbitrary algebraic commitments extractable.

## Lean proof sequence

1. **Executable relation.** Refine the elected schedule's byte acceptance
   to the paper's branch checks. Prove the algebraic special-soundness
   statements and authenticated successor invariant. Keep the
   [current correctness theorem](../Cryptix/CertiAkita.lean) separate.
   Akita Theorem 10.40 is interactive and Theorem 10.46 is classical ROM.
2. **Hash and field stages.** Model exact domains, finite queries,
   recorded outputs, absorbed encodings, setup, grinding, failures and
   verification-only queries as `OracleComp`. Show that each challenge
   decoder preserves the required probability bound or pay an explicit
   discrepancy. For rejection, include failure in the experiment.
   [StdEquiv](../Proofs/CryptixProofs/CertiFRI/Qrom/StdEquiv.lean)
   provides `stdQro_classicalVerifier_recording_bound`. Its classical
   verifier model and finite input/output spaces must be instantiated.
3. **Algebraic truth before each draw.** Reuse
   [`rbrSound_sumcheck`](../Proofs/CryptixProofs/CertiWHIR/Theory/Sumcheck.lean)
   only after fixing the relevant truth table independently of that
   challenge. Refine the cubic message and the weighted endpoints of the
   equality-factored quadratic. A computationally bound witness needs a
   proof of that independence. Audit each application of
   [`compressed_oracle_bcs_lift_bound`](../Proofs/CryptixProofs/CertiFRI/Qrom/CompressedOracle.lean).
   It takes round-by-round soundness, oracle and observation laws, and
   an implication from the forgery event to a database transition or
   digest collision. The implication is substantive.
4. **Computational bridge.** State all outstanding assumptions as explicit
   theorem arguments. Develop the one-fold truncation and collapsing games,
   then the interactive knowledge theorem. The compressed-oracle query
   model alone does not meter the computation between queries. Include a
   circuit or time bound for each computational reduction. Do not assume
   that the proposed lossy setup is injective. Require a published lemma
   matching the exact domain and joint setup, or prove the needed property.
5. **Compose and audit.** Prove Fiat–Shamir soundness with the actual
   sequential stages. Reconcile the paper's indexed coordinate streams,
   upstream implementation tapes and Ix's proposed BLAKE2b transcript.
   Instantiate a non-vacuous schedule and byte fixture. Check all costs,
   reductions, assumptions and query ranges. Extend to two folds only
   after the resulting inequality remains useful. Link the application
   and Route D theorem to those same accepted bytes.

## What Lean has checked in this review

[`ColumnBatch.false_target_bound`](../Cryptix/CertiAkita/ColumnBatch.lean)
counts the uniform column challenges on which a fixed false target
vector could agree with the true opening. The bound is `n/q` for
`n` coordinates over a field of order `q`. The 20-column example pads
to 64 slots and gives `6/q`. This bound alone is too large for the
sufficient flip budget below at the initial fp128 profile. Account for
this term in the full transcript proof, including any strengthening
of the sampling profile. The lemma assumes a fixed table and fixed
targets. The commitment and quantum oracle arguments must justify
that use in the deployed protocol.

[`scripts/CheckAkitaQrom.lean`](../scripts/CheckAkitaQrom.lean) is a
standalone research check. After building the test and proof dependencies,
run it from the proof package.

```sh
lake build --wfail CryptixTest.CertiAkita.WhirCandidates
cd Proofs
lake build CryptixProofs.CertiWHIR.Theory.WhirMCA
lake env lean -DwarningAsError=true ../scripts/CheckAkitaQrom.lean
```

- **Error accounting.** `informationBudget128` proves that for
  `1 ≤ N ≤ 2^128`, `Nv ≤ N` and `ε ≤ (3/4)/2^261`, the sum
  `16 N² ε + 16 N³/2^512 + 2 Nv/2^512` is at most half the target curve.
  This reserves room for the other losses. The calculation only applies
  once a joint round-by-round proof and recording argument justify those
  terms. Independent events need their own accounting. Even a raw
  degree-two extension with fewer than 2²⁵⁶ elements cannot by cardinality
  alone justify that sufficient threshold. Prove the actual joint
  sampling and work-predicate bound.
- **Exact support.** `shell_thresholds` proves `5^64 < 2^256` and
  `2^264 ≤ choose(256,63) × 2^63 < 2^265`. The unfiltered signed shells
  (512,46), (1024,38) and (2048,32) meet the latter cutoff. The real
  sampler's distribution and filters need separate proofs.
- **Checkpoint count.** Two width-64 nonterminals already contribute
  `65² = 4,225 > 4,096`. Akita (197) makes the classical count
  `16,900 × 2^χroot × (1 + Bterm)`. This is neither the quantum runtime
  nor the number of Fiat–Shamir rounds.

## Independent privacy gate for the blinded route

The [initial grid](../CryptixTest/CertiAkita/WhirCandidates.lean) passes
the executable certificate check. All b0 = 3 variants exceed the 132-query
per-round bound in [WhirQromGenCtx.OK](../Proofs/CryptixProofs/CertiWHIR/Qrom/WhirBadEvents.lean).
The original M22 low-blowup slack vectors also miss
[FullQrom259OK](../Proofs/CryptixProofs/CertiWHIR/Theory/WhirMCA.lean).
The research check proves `revised_full` for six candidates, covering the
executable checker, both query ceilings and the full ladder inequalities.

| m | b0 | qpow | Revised counts |
| ---: | ---: | ---: | --- |
| 20 | 4 | 28 | 124, 81, 61, 49 |
| 20 | 5 | 28 | 100, 70, 54, 45 |
| 22 | 4 | 28 | 123, 80, 60, 48, 40 |
| 22 | 5 | 28 | 99, 69, 53, 44, 38 |
| 22 | 4 | 32 | 121, 78, 59, 47, 40 |
| 22 | 5 | 32 | 97, 67, 53, 43, 37 |

Benchmark the revised M22, b0 = 4, qpow = 28 candidate first if the actual
aggregation-verifier trace fits. These checks leave the full execution
context, extraction, and privacy proofs open. The named WHIR algebraic
HVZK theorem uses fixed challenges and a particular query vector. Prove
the joint distribution of the new proof bytes, public metadata, failure
behavior, auxiliary quantum registers and oracle. Only then apply
data processing to the identical randomized wrapping channel on real
and simulated inputs.
