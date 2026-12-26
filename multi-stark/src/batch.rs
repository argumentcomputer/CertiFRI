//! Batch proving: several proofs of one system that share the lookup
//! challenges, so that lookup messages may be pushed in one proof and pulled
//! in another.
//!
//! A single [`Proof`] establishes a lookup identity over
//! its own rows: the pushed and pulled multisets cancel, so the final
//! accumulator is zero. Splitting the rows of one execution across K proofs —
//! trace shards — breaks that per-proof identity: a message pushed in shard 0
//! may be pulled in shard 3. The identity that must hold is the one over all
//! shards together, and it holds only if every shard evaluates its messages
//! under the same challenges β, γ.
//!
//! # Protocol
//!
//! 1. **Round one.** Every shard commits its stage-1 traces
//!    ([`System::prove_stage_1`]) and publishes a [`ShardHeader`]: activation
//!    bitmap, stage-1 commitment, trace heights and claims.
//! 2. **Preamble.** The headers, in shard order, together with the batch's
//!    public [`BatchMessage`]s form the [`BatchPreamble`]. Everything that
//!    contributes a lookup message anywhere in the batch is in it: the
//!    committed traces (through the commitments), the claims, and the
//!    verifier-side messages.
//! 3. **Batch transcript.** One challenger, identical for every shard, is
//!    seeded with the parameters, observes the system shape and the whole
//!    preamble, and samples β, γ ([`System::batch_challenger`]). Sampling
//!    after the preamble is what makes the challenges independent of every
//!    message, exactly as a single proof samples them after its own
//!    commitment and claims.
//! 4. **Round two.** Each shard forks the batch transcript, observes its
//!    shard index, and continues as a single proof does from the stage-2
//!    commitment on ([`System::prove_after_challenges`]). Its final
//!    accumulator is not zero: it is the shard's *residual*, the part of the
//!    global sum contributed by its rows and claims.
//!
//! The batch verifier ([`System::verify_batch`]) checks each header against
//! its proof, verifies every shard under the shared challenges and requires
//!
//! ```text
//! Σ_k residual_k  +  Σ_m multiplicity_m · (β + fingerprint(γ, args_m))⁻¹  =  0
//! ```
//!
//! where the second sum ranges over the preamble's messages. A message with
//! multiplicity one is a claim that no shard had to carry; a message with
//! multiplicity minus one is a pull the verifier performs on the batch's
//! behalf. Together they let an application close identities that no single
//! shard can — e.g. the boundary terms of a table split across shards.
//!
//! A batch with one shard and no messages proves what a single proof of the
//! same witness proves, but under a different transcript; the two are
//! deliberately distinct protocols, and neither verifier accepts the other's
//! proofs. Under stage-1 pinning the single-proof protocol is not used: a
//! proof of one shard is a batch of one shard without messages
//! ([`System::prove_one_shard`], [`System::verify_one_shard`]).
//!
//! # Stage-1 pinning
//!
//! Beyond the unique-decoding radius a committed stage-1 matrix may be close
//! to several codewords. The shards' transcripts fork after β, γ, so without
//! more the prover may pick, shard by shard and after seeing β, γ, which
//! codeword each shard follows, and so tune the residual sum. Within one
//! shard the choice is joint over its circuits, but the soundness bound
//! proved without pinning pays one Johnson list per circuit. A system whose
//! configuration enables [`ProofConfig::stage_1_pinning`] (meant for systems
//! of several circuits, proved in one shard or several; the flag is bound
//! into the challenger seed) fixes the codewords before β, γ:
//!
//! 1. The preamble is absorbed as above.
//! 2. One out-of-domain point `z₀` is drawn ([`System::pinning_transcript`]).
//! 3. For every shard in order, for every active circuit in active order,
//!    the claimed values at `z₀` of its fixed columns (if it has a fixed
//!    trace) and then of its main columns are absorbed, each as an
//!    extension element ([`ShardPins`], [`BatchProof::pinned`],
//!    [`PinningTranscript::absorb`]).
//! 4. β and γ are drawn, and every shard continues as above.
//! 5. Every shard's opening proof also opens, at `z₀`, the main matrix of
//!    each active circuit and the fixed matrix of each active circuit that
//!    has one, with the values of step 3 as the claims: the opening points of
//!    those matrices are `ζ`, `ζ·g`, `z₀` in that order. The values at `z₀`
//!    are not repeated in the shard proofs. The verifier rejects `z₀ = 0`
//!    and a `z₀` on a trace domain or a committed coset of the shard.
//!
//! Steps 1 to 4 are the same for every shard: prover and verifier compute
//! them once per batch ([`BatchTranscript`]) and fork a copy per shard. A
//! prover evaluates each shard's columns at `z₀` once, before β: from the
//! retained commitment, which the opening then reuses, or from a witness
//! supplied again, which the opening checks against the commitment it
//! evaluates at `z₀` ([`System::batch_pins`], [`ProveError`]).
//!
//! Under pinning the verifier optionally rejects a batch whose headers exceed
//! a row budget ([`ProofConfig::batch_row_budget`]): the sum over shards and
//! active circuits of `2^log_degree`, and of `2^log_degree · num_lookups`.
//! The `z₀` round of the soundness bound grows with the first sum and the
//! lookup rounds with the second, so a budget bounds them by what the headers
//! state instead of by the largest supported trace height.
//!
//! [`ProofConfig::stage_1_pinning`]: crate::config::ProofConfig::stage_1_pinning
//! [`ProofConfig::batch_row_budget`]: crate::config::ProofConfig::batch_row_budget
//!
//! # What is and is not checked here
//!
//! The batch verifier guarantees the shape agreement between preamble and
//! proofs, the shared-challenge transcript, each shard's constraints and
//! openings, and the residual sum. It attaches no meaning to the messages:
//! which messages a batch is allowed to carry, and how many, is the
//! application's policy, and an application that lets a prover choose messages
//! freely gives up soundness (with two free base-field values a prover can
//! solve the two coordinates of any target imbalance). Applications must fix
//! the admissible message set from data the verifier trusts or checks.

use crate::config::{Com, PcsError, RetainedStage1Tree, StarkGenericConfig, Val};
use crate::lookup::{try_claims_accumulator, try_messages_accumulator};
use crate::pinning::{BatchPins, ShardPins, StagePin};
use crate::prover::{AfterChallenges, Proof, Stage1, observe_claims, sample_lookup_challenges};
use crate::system::{ProverKey, System, SystemWitness};
use crate::verifier::VerificationError;
use crate::{ensure, ensure_eq};

use crate::traits::{Algebra, Field, Transcript, TwoAdicField};
use bincode::error::{DecodeError, EncodeError};
use bincode::serde::{decode_from_slice, encode_into_std_write, encode_to_vec};
use p3_util::log2_strict_usize;
use serde::{Deserialize, Serialize};

/// What a shard publishes after round one: everything about it that the
/// lookup challenges must depend on.
#[derive(Serialize, Deserialize)]
#[serde(bound = "")]
pub struct ShardHeader<SC: StarkGenericConfig> {
    /// Activation bitmap over the canonical circuit set.
    pub active: Vec<bool>,
    /// The shard's stage-1 commitment.
    pub stage_1_trace: Com<SC>,
    /// Log2 trace height of each active circuit.
    pub log_degrees: Vec<u8>,
    /// The shard's public claims, each pushed with multiplicity one.
    pub claims: Vec<Vec<Val<SC>>>,
}

impl<SC: StarkGenericConfig> Clone for ShardHeader<SC> {
    fn clone(&self) -> Self {
        Self {
            active: self.active.clone(),
            stage_1_trace: self.stage_1_trace.clone(),
            log_degrees: self.log_degrees.clone(),
            claims: self.claims.clone(),
        }
    }
}

impl<SC: StarkGenericConfig> PartialEq for ShardHeader<SC>
where
    Com<SC>: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.active == other.active
            && self.stage_1_trace == other.stage_1_trace
            && self.log_degrees == other.log_degrees
            && self.claims == other.claims
    }
}

/// What a batch prover keeps of each shard between round one, which commits
/// stage 1 and publishes the header, and round two, which proves from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retention {
    /// Hold every shard's committed stage 1 (traces, lookup witness, LDE and
    /// Merkle tree) across the barrier. Nothing is recomputed; the peak is
    /// the stage-1 state of the whole batch at once.
    Retain,
    /// Keep only the headers. Round two rebuilds each shard's witness and
    /// recommits its stage 1, which must reproduce the header the batch
    /// challenges were derived from. The peak is one shard's stage-1 state
    /// plus whatever the witness source holds, at the price of one extra
    /// witness build and stage-1 commitment per shard.
    Regenerate,
}

/// A public lookup message the verifier contributes to the batch's balance,
/// with a signed multiplicity (as a field element).
#[derive(Serialize, Deserialize)]
#[serde(bound = "")]
pub struct BatchMessage<SC: StarkGenericConfig> {
    pub args: Vec<Val<SC>>,
    pub multiplicity: Val<SC>,
}

impl<SC: StarkGenericConfig> Clone for BatchMessage<SC> {
    fn clone(&self) -> Self {
        Self {
            args: self.args.clone(),
            multiplicity: self.multiplicity,
        }
    }
}

impl<SC: StarkGenericConfig> BatchMessage<SC> {
    /// A message pushed once: the batch-level analogue of a claim.
    pub fn push(args: Vec<Val<SC>>) -> Self {
        Self {
            args,
            multiplicity: Val::<SC>::ONE,
        }
    }

    /// A message pulled once.
    pub fn pull(args: Vec<Val<SC>>) -> Self {
        Self {
            args,
            multiplicity: Val::<SC>::NEG_ONE,
        }
    }

    /// Serializes a list of messages with the encoding they have inside a
    /// batch proof ([`BatchProof::to_bytes`]): a `Vec<BatchMessage>` in the
    /// bincode configuration of [`Proof`]. This is the form in which a caller
    /// hands the expected messages to a byte-level verifier.
    pub fn list_to_bytes(messages: &[Self]) -> Result<Vec<u8>, EncodeError> {
        encode_to_vec(messages, Proof::<SC>::serde_config())
    }

    /// Decodes [`Self::list_to_bytes`], leaving nothing over.
    pub fn list_from_bytes(bytes: &[u8]) -> Result<Vec<Self>, DecodeError> {
        let (messages, num_bytes): (Vec<Self>, usize) =
            decode_from_slice(bytes, Proof::<SC>::serde_config())?;
        if num_bytes != bytes.len() {
            return Err(DecodeError::Other("trailing bytes after batch messages"));
        }
        Ok(messages)
    }
}

impl<SC: StarkGenericConfig> PartialEq for BatchMessage<SC> {
    fn eq(&self, other: &Self) -> bool {
        self.args == other.args && self.multiplicity == other.multiplicity
    }
}

impl<SC: StarkGenericConfig> Eq for BatchMessage<SC> {}

/// Everything the shared lookup challenges are derived from.
#[derive(Serialize, Deserialize)]
#[serde(bound = "")]
pub struct BatchPreamble<SC: StarkGenericConfig> {
    /// One header per shard, in shard order.
    pub headers: Vec<ShardHeader<SC>>,
    /// The verifier-side messages entering the residual sum.
    pub messages: Vec<BatchMessage<SC>>,
}

impl<SC: StarkGenericConfig> Clone for BatchPreamble<SC> {
    fn clone(&self) -> Self {
        Self {
            headers: self.headers.clone(),
            messages: self.messages.clone(),
        }
    }
}

/// One shard's input to [`System::prove_batch`]: its claims and its stage-1
/// witness.
pub struct ShardInput<SC: StarkGenericConfig> {
    pub claims: Vec<Vec<Val<SC>>>,
    pub witness: SystemWitness<Val<SC>>,
}

/// What round one leaves at the batch barrier for round two: every shard's
/// claims and header, and its stage one where round one retained it. This
/// is one prover's local state; what distributed provers exchange at the
/// barrier is the preamble — the headers and the messages — only.
pub struct BatchBarrier<SC: StarkGenericConfig> {
    claims: Vec<Vec<Vec<Val<SC>>>>,
    headers: Vec<ShardHeader<SC>>,
    retained: Vec<Option<Stage1<SC>>>,
    retained_trees: Vec<Option<RetainedStage1Tree>>,
}

impl<SC: StarkGenericConfig> BatchBarrier<SC> {
    /// The shards committed so far.
    pub fn shards(&self) -> usize {
        self.headers.len()
    }
}

/// A vector of shard proofs under one preamble.
pub struct BatchProof<SC: StarkGenericConfig> {
    pub preamble: BatchPreamble<SC>,
    /// One proof per header, in shard order.
    pub proofs: Vec<Proof<SC>>,
    /// Under stage-1 pinning, one [`ShardPins`] per header, in shard order:
    /// the claimed values at `z₀` absorbed before the lookup challenges.
    /// Empty without pinning.
    pub pinned: Vec<ShardPins<SC::Challenge>>,
}

impl<SC: StarkGenericConfig> Clone for BatchProof<SC> {
    fn clone(&self) -> Self {
        Self {
            preamble: self.preamble.clone(),
            proofs: self.proofs.clone(),
            pinned: self.pinned.clone(),
        }
    }
}

impl<SC: StarkGenericConfig> BatchProof<SC> {
    /// Serializes the batch with the same encoding as [`Proof::to_bytes`],
    /// canonicalizing every shard proof first: the preamble, the shard
    /// proofs and, under stage-1 pinning, the claimed values at `z₀` as a
    /// `Vec<Vec<Vec<Challenge>>>` (shard, active circuit, column). Without
    /// pinning nothing follows the shard proofs.
    pub fn to_bytes(&self) -> Result<Vec<u8>, EncodeError> {
        self.to_bytes_with_prefix(&[])
    }

    /// Serializes `prefix` followed by the canonical [`Self::to_bytes`] body
    /// into a single pre-sized buffer (avoiding repeated Vec doubling copies
    /// on multi-hundred-MiB multi-shard proofs).
    pub fn to_bytes_with_prefix(&self, prefix: &[u8]) -> Result<Vec<u8>, EncodeError> {
        let max_log = self
            .preamble
            .headers
            .iter()
            .flat_map(|h| h.log_degrees.iter().copied())
            .max()
            .unwrap_or(0);
        let per_shard_est = if max_log >= 18 {
            10usize << 20
        } else if max_log >= 12 {
            1usize << 20
        } else {
            4096
        };
        let est = prefix.len().saturating_add(
            self.proofs
                .len()
                .max(1)
                .saturating_mul(per_shard_est)
                .min(280usize << 20),
        );
        let mut bytes = Vec::with_capacity(est);
        bytes.extend_from_slice(prefix);
        let cfg = Proof::<SC>::serde_config();
        if SC::NEEDS_CANONICALIZATION {
            let mut proofs = self.proofs.clone();
            for proof in &mut proofs {
                SC::canonicalize_proof(proof);
            }
            encode_into_std_write((&self.preamble, &proofs), &mut bytes, cfg)?;
        } else {
            encode_into_std_write((&self.preamble, &self.proofs), &mut bytes, cfg)?;
        }
        if !self.pinned.is_empty() {
            encode_into_std_write(&self.pinned, &mut bytes, cfg)?;
        }
        Ok(bytes)
    }

    /// Decodes [`Self::to_bytes`]. Bytes after the shard proofs are the
    /// claimed values at `z₀`; they must decode to a nonempty list and leave
    /// nothing over.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError> {
        let ((preamble, proofs), num_bytes): ((BatchPreamble<SC>, Vec<Proof<SC>>), usize) =
            decode_from_slice(bytes, Proof::<SC>::serde_config())?;
        let rest = &bytes[num_bytes..];
        let pinned = if rest.is_empty() {
            Vec::new()
        } else {
            let (pinned, pinned_bytes): (Vec<ShardPins<SC::Challenge>>, usize) =
                decode_from_slice(rest, Proof::<SC>::serde_config())?;
            if pinned_bytes != rest.len() {
                return Err(DecodeError::Other("trailing bytes after batch proof"));
            }
            if pinned.is_empty() {
                return Err(DecodeError::Other("empty pinned values after batch proof"));
            }
            pinned
        };
        Ok(Self {
            preamble,
            proofs,
            pinned,
        })
    }
}

impl<SC: StarkGenericConfig> Stage1<SC> {
    /// The header this shard contributes to a batch preamble, with the claims
    /// it will carry.
    pub fn header(&self, claims: &[&[Val<SC>]]) -> ShardHeader<SC> {
        ShardHeader {
            active: self.active.clone(),
            stage_1_trace: self.stage_1_trace_commit.clone(),
            log_degrees: self
                .log_degrees
                .iter()
                .map(|&n| u8::try_from(n).expect("log degree exceeds u8"))
                .collect(),
            claims: claims.iter().map(|claim| claim.to_vec()).collect(),
        }
    }
}

/// The shared prefix of a batch's transcript, from which every shard forks:
/// the challenger after the lookup challenges, the challenges, and under
/// stage-1 pinning the pinning point `z₀`. It is computed once per batch
/// ([`System::batch_transcript`], [`PinningTranscript::absorb`],
/// [`System::verify_batch_transcript`]); every shard continues from a copy
/// of its challenger.
pub struct BatchTranscript<SC: StarkGenericConfig> {
    challenger: SC::Challenger,
    lookup_argument_challenge: SC::Challenge,
    fingerprint_challenge: SC::Challenge,
    pin_point: Option<SC::Challenge>,
}

impl<SC: StarkGenericConfig> Clone for BatchTranscript<SC>
where
    SC::Challenger: Clone,
{
    fn clone(&self) -> Self {
        Self {
            challenger: self.challenger.clone(),
            lookup_argument_challenge: self.lookup_argument_challenge,
            fingerprint_challenge: self.fingerprint_challenge,
            pin_point: self.pin_point,
        }
    }
}

impl<SC: StarkGenericConfig> BatchTranscript<SC> {
    /// The challenger after the lookup challenges.
    pub fn challenger(&self) -> &SC::Challenger {
        &self.challenger
    }

    /// The lookup argument challenge β.
    pub fn lookup_argument_challenge(&self) -> SC::Challenge {
        self.lookup_argument_challenge
    }

    /// The fingerprint challenge γ.
    pub fn fingerprint_challenge(&self) -> SC::Challenge {
        self.fingerprint_challenge
    }

    /// The pinning point `z₀`, under stage-1 pinning.
    pub fn pin_point(&self) -> Option<SC::Challenge> {
        self.pin_point
    }

    /// The transcript of shard `shard`: the shared one, then the shard's
    /// position.
    pub fn shard_challenger(&self, shard: usize) -> SC::Challenger
    where
        SC::Challenger: Clone,
    {
        let mut challenger = self.challenger.clone();
        challenger.observe_field(Val::<SC>::from_usize(shard));
        challenger
    }
}

/// The batch transcript under stage-1 pinning right after the pinning point
/// `z₀` is drawn ([`System::pinning_transcript`]): what a prover needs to
/// evaluate the claimed values, and to absorb them once they are known.
pub struct PinningTranscript<SC: StarkGenericConfig> {
    challenger: SC::Challenger,
    point: SC::Challenge,
}

impl<SC: StarkGenericConfig> PinningTranscript<SC> {
    /// The pinning point `z₀`.
    pub fn point(&self) -> SC::Challenge {
        self.point
    }

    /// Absorbs every claimed value at `z₀`, as an extension element, in the
    /// order of `pinned` (shard, active circuit, and within a circuit its
    /// fixed columns then its main columns; no lengths), then draws β and
    /// γ.
    pub fn absorb(self, pinned: &[ShardPins<SC::Challenge>]) -> BatchTranscript<SC> {
        let Self {
            mut challenger,
            point,
        } = self;
        for value in pinned.iter().flatten().flatten() {
            challenger.observe_challenge(*value);
        }
        let (lookup_argument_challenge, fingerprint_challenge) =
            sample_lookup_challenges::<SC>(&mut challenger);
        BatchTranscript {
            challenger,
            lookup_argument_challenge,
            fingerprint_challenge,
            pin_point: Some(point),
        }
    }
}

/// Why a batch prover stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The stage 1 of shard `shard`, rebuilt in round two from its witness,
    /// is not the one its round-one header describes.
    HeaderMismatch { shard: usize },
    /// The claimed values at `z₀` of circuit `circuit` in shard `shard` are
    /// not the values of its committed stage-1 columns (and fixed columns)
    /// at `z₀`: the witness they were evaluated from is not the committed
    /// one.
    PinnedValuesMismatch { shard: usize, circuit: usize },
    /// The claimed values at `z₀` of shard `shard` are missing or do not
    /// have the layout of [`ShardPins`] for its activation bitmap, or values
    /// are given without stage-1 pinning.
    PinnedValuesShape { shard: usize },
    /// `z₀` is zero or lies on a trace domain or a committed coset of shard
    /// `shard`.
    PinningPointOnDomain { shard: usize },
    /// The lookup challenges make the denominator of a claim of shard
    /// `shard` zero.
    InvalidChallenge { shard: usize },
}

impl core::fmt::Display for ProveError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::HeaderMismatch { shard } => {
                write!(f, "shard {shard} did not reproduce its round-one header")
            }
            Self::PinnedValuesMismatch { shard, circuit } => write!(
                f,
                "shard {shard}, circuit {circuit}: claimed stage-1 values at z0 disagree with \
                 the committed columns"
            ),
            Self::PinnedValuesShape { shard } => {
                write!(
                    f,
                    "shard {shard}: claimed values at z0 have the wrong layout"
                )
            }
            Self::PinningPointOnDomain { shard } => {
                write!(f, "z0 lies on a domain of shard {shard}")
            }
            Self::InvalidChallenge { shard } => write!(
                f,
                "shard {shard}: a lookup challenge makes a claim denominator zero"
            ),
        }
    }
}

impl std::error::Error for ProveError {}

fn claim_slices<SC: StarkGenericConfig>(claims: &[Vec<Val<SC>>]) -> Vec<&[Val<SC>]> {
    claims.iter().map(Vec::as_slice).collect()
}

impl<SC: StarkGenericConfig> System<SC> {
    /// The batch transcript up to and including the lookup challenges,
    /// without stage-1 pinning: the parameter-seeded challenger observes the
    /// system shape, the preprocessed commitment, every header in order
    /// (activation bitmap, stage-1 commitment, heights, length-prefixed
    /// claims), the messages, and then samples β and γ. Every shard's
    /// transcript forks from it.
    ///
    /// # Panics
    /// Panics under stage-1 pinning, whose lookup challenges also depend on
    /// the claimed values at `z₀` ([`Self::pinning_transcript`]).
    pub fn batch_transcript(&self, preamble: &BatchPreamble<SC>) -> BatchTranscript<SC> {
        assert!(
            !self.config.stage_1_pinning(),
            "a pinned batch transcript needs the claimed values at z0"
        );
        let mut challenger = self.preamble_challenger(preamble);
        let (lookup_argument_challenge, fingerprint_challenge) =
            sample_lookup_challenges::<SC>(&mut challenger);
        BatchTranscript {
            challenger,
            lookup_argument_challenge,
            fingerprint_challenge,
            pin_point: None,
        }
    }

    /// The batch transcript under stage-1 pinning up to the pinning point
    /// `z₀`, drawn right after the preamble with nothing absorbed back.
    /// [`PinningTranscript::absorb`] continues it with the claimed values.
    pub fn pinning_transcript(&self, preamble: &BatchPreamble<SC>) -> PinningTranscript<SC> {
        let mut challenger = self.preamble_challenger(preamble);
        let point: SC::Challenge = challenger.sample_challenge();
        PinningTranscript { challenger, point }
    }

    /// [`Self::batch_transcript`], as the challenger, β and γ.
    ///
    /// # Panics
    /// Panics under stage-1 pinning ([`Self::pinned_batch_challenger`]).
    pub fn batch_challenger(
        &self,
        preamble: &BatchPreamble<SC>,
    ) -> (SC::Challenger, SC::Challenge, SC::Challenge) {
        let transcript = self.batch_transcript(preamble);
        (
            transcript.challenger,
            transcript.lookup_argument_challenge,
            transcript.fingerprint_challenge,
        )
    }

    /// [`Self::pinning_transcript`], as the challenger and `z₀`.
    pub fn pinning_point(&self, preamble: &BatchPreamble<SC>) -> (SC::Challenger, SC::Challenge) {
        let transcript = self.pinning_transcript(preamble);
        (transcript.challenger, transcript.point)
    }

    /// The batch transcript under stage-1 pinning, up to and including the
    /// lookup challenges: [`Self::pinning_transcript`], then
    /// [`PinningTranscript::absorb`] of `pins`. Returns the transcript, `z₀`,
    /// `β` and `γ`.
    pub fn pinned_batch_challenger(
        &self,
        preamble: &BatchPreamble<SC>,
        pins: &[ShardPins<SC::Challenge>],
    ) -> (SC::Challenger, SC::Challenge, SC::Challenge, SC::Challenge) {
        let pinning = self.pinning_transcript(preamble);
        let point = pinning.point;
        let transcript = pinning.absorb(pins);
        (
            transcript.challenger,
            point,
            transcript.lookup_argument_challenge,
            transcript.fingerprint_challenge,
        )
    }

    /// The batch transcript before its first challenge: the parameter-seeded
    /// challenger after the system shape, the preprocessed commitment, every
    /// header and the messages.
    fn preamble_challenger(&self, preamble: &BatchPreamble<SC>) -> SC::Challenger {
        let mut challenger = self
            .config
            .initialise_challenger_for_mode(crate::config::TranscriptMode::Batch);
        self.observe_shape(&mut challenger);
        if let Some(commit) = &self.preprocessed_commit {
            challenger.observe_commitment(commit.clone());
        }
        challenger.observe_field(Val::<SC>::from_usize(preamble.headers.len()));
        for header in &preamble.headers {
            for &is_active in &header.active {
                challenger.observe_field(Val::<SC>::from_bool(is_active));
            }
            challenger.observe_commitment(header.stage_1_trace.clone());
            challenger.observe_field(Val::<SC>::from_usize(header.log_degrees.len()));
            for &log_degree in &header.log_degrees {
                challenger.observe_field(Val::<SC>::from_u8(log_degree));
            }
            observe_claims::<SC>(&mut challenger, &claim_slices::<SC>(&header.claims));
        }
        challenger.observe_field(Val::<SC>::from_usize(preamble.messages.len()));
        for message in &preamble.messages {
            challenger.observe_field(Val::<SC>::from_usize(message.args.len()));
            challenger.observe_field_slice(&message.args);
            challenger.observe_field(message.multiplicity);
        }
        challenger
    }

    /// The accumulator contributed by the batch's messages:
    /// `Σ multiplicity · (β + fingerprint(γ, args))⁻¹`.
    ///
    /// # Panics
    /// Panics if any message denominator is zero, even when its multiplicity is zero.
    pub fn messages_accumulator(
        lookup_argument_challenge: SC::Challenge,
        fingerprint_challenge: &SC::Challenge,
        messages: &[BatchMessage<SC>],
    ) -> SC::Challenge {
        try_messages_accumulator(
            lookup_argument_challenge,
            fingerprint_challenge,
            messages
                .iter()
                .map(|message| (message.args.as_slice(), message.multiplicity)),
        )
        .expect("lookup challenge makes a batch message denominator zero")
    }

    fn verify_preamble_headers(
        &self,
        preamble: &BatchPreamble<SC>,
    ) -> Result<(), VerificationError<PcsError<SC>>> {
        let is_zk = self.config.is_zk();
        let zk_shift = usize::from(is_zk);
        ensure!(
            !self.circuits.is_empty(),
            VerificationError::InvalidSystem;
            "system has no circuits"
        );
        if let Err(reason) = self.check_well_formed() {
            tracing::debug!(reason, "malformed system");
            return Err(VerificationError::InvalidSystem);
        }
        if is_zk {
            ensure!(
                self.config.zk_randomizer_width() >= crate::p3_adapter::zk::ZK_RANDOMIZER_WIDTH
                    && self.config.log_blowup() >= 1,
                VerificationError::InvalidSystem;
                randomizer_width = self.config.zk_randomizer_width(),
                log_blowup = self.config.log_blowup(),
                "invalid v6-zk randomizer width or log_blowup"
            );
        }
        let num_preprocessed = self
            .preprocessed_indices
            .iter()
            .map(|i| usize::from(i.is_some()))
            .sum::<usize>();
        ensure_eq!(
            self.preprocessed_commit.is_none(),
            num_preprocessed == 0,
            VerificationError::InvalidSystem;
            commitment_present = self.preprocessed_commit.is_some(),
            num_preprocessed,
            "preprocessed commitment does not match configured circuits"
        );
        if let Some(commit) = &self.preprocessed_commit {
            let max_prep_height = self
                .circuits
                .iter()
                .zip(&self.preprocessed_indices)
                .filter_map(|(circuit, idx)| idx.map(|_| circuit.preprocessed_height))
                .max()
                .unwrap_or(0);
            ensure!(
                max_prep_height > 0
                    && max_prep_height.is_power_of_two()
                    && self.config.validate_commitment_cap(
                        commit,
                        log2_strict_usize(max_prep_height) + zk_shift + self.config.log_blowup(),
                    ),
                VerificationError::InvalidSystem;
                max_prep_height,
                "preprocessed commitment cap root count mismatch"
            );
        }
        ensure!(
            !preamble.headers.is_empty(),
            VerificationError::BatchShapeMismatch;
            "batch preamble has no shard headers"
        );
        let min_log_degree = self.config.min_log_degree();
        let max_log_degree = self.config.max_log_degree();
        let max_log_quotient_domain = self.config.max_log_quotient_domain();
        let max_quotient_degree = self.config.max_quotient_degree();
        let log_blowup = self.config.log_blowup();
        for (idx, header) in preamble.headers.iter().enumerate() {
            ensure!(
                header.active.len() == self.circuits.len(),
                VerificationError::BatchShapeMismatch;
                shard = idx,
                expected = self.circuits.len(),
                got = header.active.len(),
                "batch preamble header activation bitmap length mismatch"
            );
            let active_indices: Vec<usize> = header
                .active
                .iter()
                .enumerate()
                .filter_map(|(ci, &is_active)| is_active.then_some(ci))
                .collect();
            ensure!(
                !active_indices.is_empty() && header.log_degrees.len() == active_indices.len(),
                VerificationError::BatchShapeMismatch;
                shard = idx,
                active_count = active_indices.len(),
                log_degrees_len = header.log_degrees.len(),
                "batch preamble header log_degrees count mismatch"
            );
            for (&ci, &log_degree) in active_indices.iter().zip(&header.log_degrees) {
                let circuit = &self.circuits[ci];
                if circuit.preprocessed_height != 0 {
                    ensure_eq!(
                        1usize.checked_shl(u32::from(log_degree)),
                        Some(circuit.preprocessed_height),
                        VerificationError::BatchShapeMismatch;
                        shard = idx,
                        circuit = ci,
                        log_degree,
                        expected_height = circuit.preprocessed_height,
                        "batch preamble header trace height does not match preprocessed height"
                    );
                }
                let quotient_degree = circuit.quotient_degree_for(is_zk);
                ensure!(
                    quotient_degree <= max_quotient_degree,
                    VerificationError::InvalidSystem;
                    shard = idx,
                    circuit = ci,
                    quotient_degree,
                    max_quotient_degree,
                    "batch circuit quotient degree exceeds PCS blowup budget"
                );
                if is_zk {
                    ensure!(
                        usize::from(log_degree) >= min_log_degree,
                        VerificationError::BatchShapeMismatch;
                        shard = idx,
                        circuit = ci,
                        log_degree,
                        min_log_degree,
                        "batch preamble header trace height below v6-zk minimum floor"
                    );
                }
                ensure!(
                    usize::from(log_degree) <= max_log_degree
                        && usize::from(log_degree) < usize::BITS as usize
                        && usize::from(log_degree) + zk_shift + log2_strict_usize(quotient_degree)
                            <= max_log_quotient_domain,
                    VerificationError::BatchShapeMismatch;
                    shard = idx,
                    circuit = ci,
                    log_degree,
                    quotient_degree,
                    max_log_degree,
                    max_log_quotient_domain,
                    "batch preamble header trace or quotient domain exceeds supported size"
                );
            }
            let max_log_lde_height = header
                .log_degrees
                .iter()
                .copied()
                .map(usize::from)
                .max()
                .expect("active_indices is non-empty")
                + zk_shift
                + log_blowup;
            ensure!(
                self.config
                    .validate_commitment_cap(&header.stage_1_trace, max_log_lde_height),
                VerificationError::BatchShapeMismatch;
                shard = idx,
                max_log_lde_height,
                "batch preamble header stage-1 commitment cap root count mismatch"
            );
        }
        if self.config.stage_1_pinning()
            && let Some(budget) = self.config.batch_row_budget()
        {
            // Every log degree is at most `max_log_degree` (< usize::BITS) by
            // the checks above; the sums saturate instead of wrapping.
            let mut rows: u128 = 0;
            let mut lookup_rows: u128 = 0;
            for header in &preamble.headers {
                let active = header
                    .active
                    .iter()
                    .enumerate()
                    .filter_map(|(ci, &is_active)| is_active.then_some(ci));
                for (ci, &log_degree) in active.zip(&header.log_degrees) {
                    let height = 1u128 << log_degree;
                    let lookups = self.circuits[ci].num_lookups as u128;
                    rows = rows.saturating_add(height);
                    lookup_rows = lookup_rows.saturating_add(height.saturating_mul(lookups));
                }
            }
            ensure!(
                rows <= budget.rows && lookup_rows <= budget.lookup_rows,
                VerificationError::BatchShapeMismatch;
                rows,
                lookup_rows,
                rows_budget = budget.rows,
                lookup_rows_budget = budget.lookup_rows,
                "batch preamble exceeds the row budget"
            );
        }
        Ok(())
    }

    /// Verifies shard `shard` of a batch and returns its residual (final
    /// accumulator). The shard's header must describe `proof` exactly.
    /// `pinned` is the batch's [`BatchProof::pinned`]: one entry per header
    /// under stage-1 pinning, empty otherwise. To verify several shards of
    /// one batch, compute the shared transcript once
    /// ([`Self::verify_batch_transcript`]) and use
    /// [`Self::verify_batch_shard_from`].
    pub fn verify_batch_shard(
        &self,
        preamble: &BatchPreamble<SC>,
        pinned: &[ShardPins<SC::Challenge>],
        shard: usize,
        proof: &Proof<SC>,
    ) -> Result<SC::Challenge, VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
        Com<SC>: PartialEq,
    {
        let transcript = self.verify_batch_transcript(preamble, pinned)?;
        self.verify_shard_with(preamble, pinned, shard, proof, transcript)
    }

    /// The shared transcript of a batch, as the verifier derives it, after
    /// checking the preamble against the system ([`Self::verify_batch`]) and
    /// that the claimed values at `z₀` are present exactly under stage-1
    /// pinning and have the layout of [`ShardPins`] for every header.
    pub fn verify_batch_transcript(
        &self,
        preamble: &BatchPreamble<SC>,
        pinned: &[ShardPins<SC::Challenge>],
    ) -> Result<BatchTranscript<SC>, VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
    {
        self.verify_preamble_headers(preamble)?;
        if !self.config.stage_1_pinning() {
            ensure!(
                pinned.is_empty(),
                VerificationError::InvalidProofShape;
                "claimed values at z0 in a batch without stage-1 pinning"
            );
            return Ok(self.batch_transcript(preamble));
        }
        ensure!(
            pinned.len() == preamble.headers.len()
                && preamble
                    .headers
                    .iter()
                    .zip(pinned)
                    .all(|(header, pins)| self.shard_pins_shape_ok(&header.active, pins)),
            VerificationError::InvalidProofShape;
            "claimed values at z0 do not match the headers"
        );
        Ok(self.pinning_transcript(preamble).absorb(pinned))
    }

    /// Verifies shard `shard` of a batch from the batch's shared transcript
    /// ([`Self::verify_batch_transcript`] of the same `preamble` and
    /// `pinned`) and returns its residual, as [`Self::verify_batch_shard`].
    pub fn verify_batch_shard_from(
        &self,
        preamble: &BatchPreamble<SC>,
        pinned: &[ShardPins<SC::Challenge>],
        transcript: &BatchTranscript<SC>,
        shard: usize,
        proof: &Proof<SC>,
    ) -> Result<SC::Challenge, VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
        Com<SC>: PartialEq,
        SC::Challenger: Clone,
    {
        self.verify_shard_with(preamble, pinned, shard, proof, transcript.clone())
    }

    fn verify_shard_with(
        &self,
        preamble: &BatchPreamble<SC>,
        pinned: &[ShardPins<SC::Challenge>],
        shard: usize,
        proof: &Proof<SC>,
        transcript: BatchTranscript<SC>,
    ) -> Result<SC::Challenge, VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
        Com<SC>: PartialEq,
    {
        let header = preamble
            .headers
            .get(shard)
            .ok_or(VerificationError::BatchShapeMismatch)?;
        let quotient_degrees = self.verify_shape(proof)?;
        // The challenges were derived from the header, so the proof must be
        // the one the header describes.
        ensure!(
            header.active == proof.active
                && header.stage_1_trace == proof.commitments.stage_1_trace
                && header.log_degrees == proof.log_degrees,
            VerificationError::BatchShapeMismatch;
            shard,
            "batch header does not match shard proof"
        );
        let BatchTranscript {
            mut challenger,
            lookup_argument_challenge,
            fingerprint_challenge,
            pin_point,
        } = transcript;
        let pin = match pin_point {
            Some(point) => Some(StagePin {
                point,
                values: pinned
                    .get(shard)
                    .ok_or(VerificationError::InvalidProofShape)?,
                from_commitment: false,
            }),
            None => None,
        };
        challenger.observe_field(Val::<SC>::from_usize(shard));
        let acc = try_claims_accumulator(
            lookup_argument_challenge,
            &fingerprint_challenge,
            &claim_slices::<SC>(&header.claims),
        )
        .ok_or(VerificationError::InvalidChallenge)?;
        self.verify_after_challenges_pinned(
            proof,
            &quotient_degrees,
            challenger,
            AfterChallenges {
                lookup_argument_challenge,
                fingerprint_challenge,
                acc,
            },
            pin,
        )?;
        proof
            .intermediate_accumulators
            .last()
            .copied()
            .ok_or(VerificationError::InvalidProofShape)
    }

    /// Verifies a batch: header/proof agreement, every shard under the shared
    /// challenges, and the residual sum against the preamble's messages.
    ///
    /// The claims and messages are read from `batch.preamble`, i.e. from the
    /// proof: an accepted batch proves only the statement its preamble states.
    /// The caller must compare the headers' claims (and the messages) with the
    /// ones it expects.
    pub fn verify_batch(
        &self,
        batch: &BatchProof<SC>,
    ) -> Result<(), VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
        Com<SC>: PartialEq,
        SC::Challenger: Clone,
    {
        let _timer = crate::prover::PhaseTimer::start("verify_batch");
        let BatchProof {
            preamble,
            proofs,
            pinned,
        } = batch;
        ensure!(
            !preamble.headers.is_empty() && preamble.headers.len() == proofs.len(),
            VerificationError::BatchShapeMismatch;
            header_count = preamble.headers.len(),
            proof_count = proofs.len(),
            "invalid batch header/proof counts"
        );
        let transcript = self.verify_batch_transcript(preamble, pinned)?;
        let mut total = try_messages_accumulator(
            transcript.lookup_argument_challenge,
            &transcript.fingerprint_challenge,
            preamble
                .messages
                .iter()
                .map(|message| (message.args.as_slice(), message.multiplicity)),
        )
        .ok_or(VerificationError::InvalidChallenge)?;
        for (shard, proof) in proofs.iter().enumerate() {
            total += self.verify_batch_shard_from(preamble, pinned, &transcript, shard, proof)?;
        }
        ensure_eq!(
            total,
            <SC::Challenge as Algebra<SC::Challenge>>::ZERO,
            VerificationError::UnbalancedBatch
        );
        Ok(())
    }

    /// Verifies a proof of one shard ([`Self::prove_one_shard`]): a batch of
    /// exactly one shard and no messages, whose header carries exactly
    /// `claims`, accepted by [`Self::verify_batch`]. Under stage-1 pinning
    /// this is the verifier of a single proof.
    pub fn verify_one_shard(
        &self,
        claims: &[&[Val<SC>]],
        batch: &BatchProof<SC>,
    ) -> Result<(), VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
        Com<SC>: PartialEq,
        SC::Challenger: Clone,
    {
        let preamble = &batch.preamble;
        ensure!(
            preamble.headers.len() == 1 && batch.proofs.len() == 1 && preamble.messages.is_empty(),
            VerificationError::BatchShapeMismatch;
            header_count = preamble.headers.len(),
            message_count = preamble.messages.len(),
            "a proof of one shard is a batch of one shard without messages"
        );
        let carried = &preamble.headers[0].claims;
        ensure!(
            carried.len() == claims.len()
                && carried
                    .iter()
                    .zip(claims)
                    .all(|(carried, &claim)| carried.as_slice() == claim),
            VerificationError::InvalidClaim;
            "the shard carries other claims than the expected ones"
        );
        self.verify_batch(batch)
    }

    /// Verifies a batch against the statement it must prove: the claims its
    /// headers carry, in shard order, must be exactly `claims`, and the
    /// messages of its preamble exactly `messages`, in order; then
    /// [`Self::verify_batch`].
    ///
    /// Claims and messages both enter the lookup sum the batch verifier
    /// checks, and both are read from the proof, so an accepted batch states
    /// balance against them only once the caller has fixed both. A caller
    /// that learns the messages from the proof (`batch.preamble.messages`)
    /// applies its own policy to them before passing them in.
    pub fn verify_batch_statement(
        &self,
        claims: &[&[Val<SC>]],
        messages: &[BatchMessage<SC>],
        batch: &BatchProof<SC>,
    ) -> Result<(), VerificationError<PcsError<SC>>>
    where
        Val<SC>: TwoAdicField + Ord,
        Com<SC>: PartialEq,
        SC::Challenger: Clone,
    {
        let preamble = &batch.preamble;
        ensure!(
            preamble
                .headers
                .iter()
                .flat_map(|header| header.claims.iter().map(Vec::as_slice))
                .eq(claims.iter().copied()),
            VerificationError::InvalidClaim;
            "the batch carries other claims than the expected ones"
        );
        ensure!(
            preamble.messages.as_slice() == messages,
            VerificationError::InvalidMessages;
            "the batch carries other messages than the expected ones"
        );
        self.verify_batch(batch)
    }
}

impl<SC> System<SC>
where
    SC: StarkGenericConfig,
    Val<SC>: TwoAdicField + Ord,
{
    /// Round two for one shard: forks the batch's shared transcript
    /// (computed once per batch: [`Self::batch_transcript`] or
    /// [`PinningTranscript::absorb`]) at the shard index and proves from the
    /// committed stage 1. `claims` must be the claims recorded in the shard's
    /// header. `pins` is empty without stage-1 pinning, and otherwise holds
    /// the claimed values at `z₀` of every shard, the ones the transcript
    /// absorbed; when shard `shard`'s values were evaluated from its
    /// retained stage 1 ([`Self::batch_pins`]), `stage_1` must be that stage
    /// 1.
    ///
    /// Under pinning, the opening proof takes values evaluated from the
    /// shard's committed stage 1 as its values at `z₀`. Values obtained some
    /// other way (a witness supplied again, or [`BatchPins::new`]) are
    /// checked against the committed columns, at the cost of evaluating
    /// them at `z₀` in the opening.
    #[tracing::instrument(level = "info", skip_all, name = "stark/prove_batch_shard")]
    pub fn prove_batch_shard(
        &self,
        key: &ProverKey<SC>,
        stage_1: Stage1<SC>,
        claims: &[&[Val<SC>]],
        transcript: &BatchTranscript<SC>,
        pins: &BatchPins<SC::Challenge>,
        shard: usize,
    ) -> Result<Proof<SC>, ProveError>
    where
        SC::Challenger: Clone,
    {
        let _timer = crate::prover::PhaseTimer::start("batch_shard");
        let pin = match transcript.pin_point {
            Some(point) => {
                let (values, from_commitment) = pins
                    .shard(shard)
                    .filter(|(values, _)| self.shard_pins_shape_ok(&stage_1.active, values))
                    .ok_or(ProveError::PinnedValuesShape { shard })?;
                if !self.pinning_point_ok(point, stage_1.log_degrees.iter().copied()) {
                    return Err(ProveError::PinningPointOnDomain { shard });
                }
                Some(StagePin {
                    point,
                    values,
                    from_commitment,
                })
            }
            None if pins.values().is_empty() => None,
            None => return Err(ProveError::PinnedValuesShape { shard }),
        };
        let acc = try_claims_accumulator(
            transcript.lookup_argument_challenge,
            &transcript.fingerprint_challenge,
            claims,
        )
        .ok_or(ProveError::InvalidChallenge { shard })?;
        self.prove_after_challenges_pinned(
            key,
            stage_1,
            transcript.shard_challenger(shard),
            AfterChallenges {
                lookup_argument_challenge: transcript.lookup_argument_challenge,
                fingerprint_challenge: transcript.fingerprint_challenge,
                acc,
            },
            pin,
        )
        .map_err(|mismatch| ProveError::PinnedValuesMismatch {
            shard,
            circuit: mismatch.circuit,
        })
    }

    /// The claimed values at `z₀ = point` of every shard of a batch under
    /// stage-1 pinning, between round one and round two: a shard whose stage
    /// 1 was retained is evaluated from its commitment, any other from the
    /// witness `witness(shard)` supplies; the fixed columns are evaluated
    /// once per circuit from the key and shared. Values evaluated from a
    /// commitment are marked so ([`BatchPins`]): the shard's opening proof
    /// then reuses them, while the others are checked against the stage 1
    /// the shard is proved from.
    pub fn batch_pins<W, T, E>(
        &self,
        key: &ProverKey<SC>,
        preamble: &BatchPreamble<SC>,
        point: SC::Challenge,
        retained: &[Option<Stage1<SC>>],
        mut witness: W,
    ) -> Result<BatchPins<SC::Challenge>, E>
    where
        W: FnMut(usize) -> Result<T, E>,
        T: Into<crate::witness::PreparedWitness<Val<SC>>>,
    {
        let _g = tracing::info_span!("stark/batch_pins").entered();
        #[cfg(feature = "cuda")]
        let _pin_cache_guard = crate::cuda::enter_batch_pins_cache_scope();
        let fixed = self.fixed_values_for(
            key,
            preamble.headers.iter().map(|h| h.active.as_slice()),
            point,
        );
        let mut values = Vec::with_capacity(retained.len());
        for (shard, stage_1) in retained.iter().enumerate() {
            values.push(match stage_1 {
                Some(stage_1) => self.stage_1_pins(stage_1, &fixed, point),
                None => self.witness_pins(witness(shard)?.into(), &fixed, point),
            });
        }
        let from_commitment = retained.iter().map(Option::is_some).collect();
        Ok(BatchPins::with_provenance(values, from_commitment))
    }

    /// The shared transcript of a batch on the prover's side, and under
    /// stage-1 pinning the claimed values it absorbed ([`Self::batch_pins`]).
    fn prover_transcript<W, T, E>(
        &self,
        key: &ProverKey<SC>,
        preamble: &BatchPreamble<SC>,
        retained: &[Option<Stage1<SC>>],
        witness: W,
    ) -> Result<(BatchTranscript<SC>, BatchPins<SC::Challenge>), E>
    where
        W: FnMut(usize) -> Result<T, E>,
        T: Into<crate::witness::PreparedWitness<Val<SC>>>,
    {
        if !self.config.stage_1_pinning() {
            return Ok((self.batch_transcript(preamble), BatchPins::default()));
        }
        let pinning = self.pinning_transcript(preamble);
        let pins = self.batch_pins(key, preamble, pinning.point(), retained, witness)?;
        Ok((pinning.absorb(pins.values()), pins))
    }

    /// Proves a batch in one process from shards built on demand: shard `k`
    /// carries `claims[k]` and the witness `witness(k)` builds. Round one for
    /// every shard, the preamble, then round two for every shard, keeping
    /// what `retention` says between the two. Distributed provers run the
    /// same three steps with the preamble exchanged between them.
    ///
    /// Under [`Retention::Regenerate`], `witness` is called again for every
    /// shard in round two, and under stage-1 pinning once more in between,
    /// and must return the same witness every time: the shard's stage-1
    /// commitment is what the batch challenges were derived from. A witness
    /// that differs is reported as [`ProveError::HeaderMismatch`] or
    /// [`ProveError::PinnedValuesMismatch`].
    ///
    /// # Panics
    /// Panics if `claims` is empty or if any shard's traces are all empty.
    pub fn prove_batch_with<W, T>(
        &self,
        key: &ProverKey<SC>,
        claims: &[Vec<Vec<Val<SC>>>],
        messages: Vec<BatchMessage<SC>>,
        retention: Retention,
        mut witness: W,
    ) -> Result<BatchProof<SC>, ProveError>
    where
        Com<SC>: PartialEq,
        W: FnMut(usize) -> T,
        T: Into<crate::witness::PreparedWitness<Val<SC>>> + Send,
        Self: Sync,
        ProverKey<SC>: Sync,
        BatchPreamble<SC>: Sync,
        SystemWitness<Val<SC>>: Send,
        Stage1<SC>: Send,
        Com<SC>: Send,
        Proof<SC>: Send,
        SC::Challenger: Clone + Sync,
        SC::Challenge: Sync,
    {
        assert!(!claims.is_empty(), "cannot prove an empty batch");
        let round_one = claims
            .iter()
            .enumerate()
            .map(|(shard, claims)| (claims.clone(), witness(shard)));
        let barrier = self.batch_round_one(round_one, retention);
        self.batch_round_two(key, barrier, messages, witness)
    }

    /// Round one of a batch over a stream of shards — each item a shard's
    /// claims and witness — so a shard's witness can be produced only when
    /// its turn comes and released once committed, and the shard count need
    /// not be known up front. Returns the barrier: what round two needs.
    ///
    /// # Panics
    /// Panics if any shard's traces are all empty.
    ///
    /// Shards are committed on a separate thread while the stream produces
    /// the next shard's witness on the calling thread; at most one witness
    /// is held ahead of the prover.
    #[tracing::instrument(level = "info", skip_all, name = "stark/batch_round_one")]
    pub fn batch_round_one<I, T>(&self, round_one: I, retention: Retention) -> BatchBarrier<SC>
    where
        I: IntoIterator<Item = (Vec<Vec<Val<SC>>>, T)>,
        T: Into<crate::witness::PreparedWitness<Val<SC>>> + Send,
        Self: Sync,
        SystemWitness<Val<SC>>: Send,
        Stage1<SC>: Send,
        Com<SC>: Send,
    {
        let mut barrier = BatchBarrier {
            claims: Vec::new(),
            headers: Vec::new(),
            retained: Vec::new(),
            retained_trees: Vec::new(),
        };
        let Ok(()) = consume_ahead(round_one.into_iter(), |shard, (claims, witness)| {
            let _g = tracing::info_span!("stark/batch_round_1", shard).entered();
            let stage_1 = match retention {
                Retention::Retain => self.prove_stage_1(witness),
                Retention::Regenerate => self.prove_stage_1_header_only(witness),
            };
            barrier
                .headers
                .push(stage_1.header(&claim_slices::<SC>(&claims)));
            match retention {
                Retention::Retain => {
                    barrier.retained.push(Some(stage_1));
                    barrier.retained_trees.push(None);
                }
                Retention::Regenerate => {
                    let tree = self.extract_stage_1_tree(&stage_1);
                    barrier.retained.push(None);
                    barrier.retained_trees.push(tree);
                }
            }
            barrier.claims.push(claims);
            Ok::<(), core::convert::Infallible>(())
        });
        barrier
    }

    /// Round two: the preamble from the barrier's headers and `messages`,
    /// the shared transcript (under stage-1 pinning with the claimed values
    /// at `z₀` of every shard, the shards round one did not retain evaluated
    /// from `witness(k)`), then every shard's proof, rebuilding shard `k`'s
    /// stage one from `witness(k)` where round one retained none. A rebuilt
    /// shard that does not reproduce its round-one header, or whose
    /// committed columns disagree with its claimed values at `z₀`, stops the
    /// batch with an error.
    ///
    /// # Panics
    /// Panics if the barrier holds no shard.
    ///
    /// Shards are proven on a separate thread while `witness(k + 1)` runs
    /// on the calling thread for every shard round one did not retain; at
    /// most one witness is held ahead of the prover.
    #[tracing::instrument(level = "info", skip_all, name = "stark/batch_round_two")]
    pub fn batch_round_two<W, T>(
        &self,
        key: &ProverKey<SC>,
        barrier: BatchBarrier<SC>,
        messages: Vec<BatchMessage<SC>>,
        mut witness: W,
    ) -> Result<BatchProof<SC>, ProveError>
    where
        Com<SC>: PartialEq,
        W: FnMut(usize) -> T,
        T: Into<crate::witness::PreparedWitness<Val<SC>>> + Send,
        Self: Sync,
        ProverKey<SC>: Sync,
        BatchPreamble<SC>: Sync,
        SystemWitness<Val<SC>>: Send,
        Stage1<SC>: Send,
        Com<SC>: Send,
        Proof<SC>: Send,
        SC::Challenger: Clone + Sync,
        SC::Challenge: Sync,
    {
        let BatchBarrier {
            claims,
            headers,
            retained,
            retained_trees,
        } = barrier;
        assert!(!claims.is_empty(), "cannot prove an empty batch");
        let preamble = BatchPreamble { headers, messages };
        let Ok((transcript, pins)) = self.prover_transcript(key, &preamble, &retained, |shard| {
            Ok::<_, core::convert::Infallible>(witness(shard))
        });
        let mut proofs = Vec::with_capacity(claims.len());
        let rebuilt: Vec<bool> = retained.iter().map(Option::is_none).collect();
        let mut retained = retained.into_iter();
        let mut retained_trees = retained_trees.into_iter();
        let items = (0..claims.len()).map(|shard| rebuilt[shard].then(|| witness(shard)));
        consume_ahead(items, |shard, witness| {
            let _g = tracing::info_span!("stark/batch_round_2", shard).entered();
            let retained = retained.next().expect("one retained slot per shard");
            let retained_tree = retained_trees
                .next()
                .expect("one retained tree slot per shard");
            let claims = claim_slices::<SC>(&claims[shard]);
            let stage_1 = match (witness, retained) {
                (None, Some(stage_1)) => stage_1,
                (Some(witness), None) => {
                    let stage_1 = self.prove_stage_1_with_retained_tree(witness, retained_tree);
                    if !header_matches(&preamble, shard, &stage_1.header(&claims)) {
                        return Err(ProveError::HeaderMismatch { shard });
                    }
                    stage_1
                }
                _ => unreachable!("a shard is either retained or rebuilt"),
            };
            proofs.push(self.prove_batch_shard(
                key,
                stage_1,
                &claims,
                &transcript,
                &pins,
                shard,
            )?);
            Ok(())
        })?;
        Ok(BatchProof {
            preamble,
            proofs,
            pinned: pins.into_values(),
        })
    }

    /// Proves a batch from shards built up front, retaining every shard's
    /// stage 1 across the barrier ([`Retention::Retain`]).
    ///
    /// # Panics
    /// Panics if `shards` is empty or any shard's traces are all empty, or
    /// with negligible probability if a challenge makes a claim denominator
    /// zero or `z₀` falls on a domain of a shard.
    pub fn prove_batch(
        &self,
        key: &ProverKey<SC>,
        shards: Vec<ShardInput<SC>>,
        messages: Vec<BatchMessage<SC>>,
    ) -> BatchProof<SC>
    where
        Com<SC>: PartialEq,
        Self: Sync,
        ProverKey<SC>: Sync,
        BatchPreamble<SC>: Sync,
        SystemWitness<Val<SC>>: Send,
        Stage1<SC>: Send,
        Com<SC>: Send,
        Proof<SC>: Send,
        SC::Challenger: Clone + Sync,
        SC::Challenge: Sync,
    {
        let (claims, mut witnesses): (Vec<_>, Vec<_>) = shards
            .into_iter()
            .map(|shard| (shard.claims, Some(shard.witness)))
            .unzip();
        self.prove_batch_with(key, &claims, messages, Retention::Retain, |shard| {
            witnesses[shard].take().expect("each shard is built once")
        })
        .unwrap_or_else(|e| panic!("{e}"))
    }

    /// A proof of one shard of the system from its committed stage 1: a
    /// batch of one shard and no messages whose header carries `claims`
    /// ([`Self::verify_one_shard`]). Under stage-1 pinning this is how a
    /// single proof is made: it pins the stage-1 columns of every active
    /// circuit at `z₀` before the lookup challenges, which the single-proof
    /// protocol ([`Self::prove_committed`]) does not.
    pub fn prove_one_shard(
        &self,
        key: &ProverKey<SC>,
        claims: &[&[Val<SC>]],
        stage_1: Stage1<SC>,
    ) -> Result<BatchProof<SC>, ProveError>
    where
        SC::Challenger: Clone,
    {
        let claims: Vec<Vec<Val<SC>>> = claims.iter().map(|claim| claim.to_vec()).collect();
        let preamble = BatchPreamble {
            headers: vec![stage_1.header(&claim_slices::<SC>(&claims))],
            messages: Vec::new(),
        };
        let retained = [Some(stage_1)];
        let Ok((transcript, pins)) = self.prover_transcript(
            key,
            &preamble,
            &retained,
            |_| -> Result<crate::witness::PreparedWitness<Val<SC>>, core::convert::Infallible> {
                unreachable!("the shard is retained")
            },
        );
        let [Some(stage_1)] = retained else {
            unreachable!("the shard is retained")
        };
        let proof = self.prove_batch_shard(
            key,
            stage_1,
            &claim_slices::<SC>(&claims),
            &transcript,
            &pins,
            0,
        )?;
        Ok(BatchProof {
            preamble,
            proofs: vec![proof],
            pinned: pins.into_values(),
        })
    }
}

/// Whether `header` is the header of shard `shard` of `preamble`.
fn header_matches<SC: StarkGenericConfig>(
    preamble: &BatchPreamble<SC>,
    shard: usize,
    header: &ShardHeader<SC>,
) -> bool
where
    Com<SC>: PartialEq,
{
    preamble.headers.get(shard) == Some(header)
}

/// Calls `consume(i, item)` for each item of `items` in order, on a
/// separate thread, while `items` yields the next item on the calling
/// thread; a rendezvous channel keeps at most one item ahead of the
/// consumer. The consumer enters the caller's current tracing span, so its
/// spans nest where a sequential loop's would. The first error `consume`
/// returns stops the stream and is returned.
fn consume_ahead<T, I, F, E>(items: I, mut consume: F) -> Result<(), E>
where
    T: Send,
    I: Iterator<Item = T>,
    F: FnMut(usize, T) -> Result<(), E> + Send,
    E: Send,
{
    let span = tracing::Span::current();
    std::thread::scope(|scope| {
        let (sender, receiver) = std::sync::mpsc::sync_channel::<T>(0);
        let consumer = scope.spawn(move || {
            let _g = span.entered();
            for (i, item) in receiver.into_iter().enumerate() {
                consume(i, item)?;
            }
            Ok(())
        });
        for item in items {
            if sender.send(item).is_err() {
                break;
            }
        }
        drop(sender);
        consumer
            .join()
            .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_circuits::u32_add::tests::{AddCalls, byte_system};
    use crate::types::{CommitmentParameters, FriParameters, GoldilocksBlake3Config, Val};
    use p3_matrix::Matrix;
    use p3_matrix::dense::RowMajorMatrix;

    const ADD_WIDTH: usize = 14;

    fn config() -> GoldilocksBlake3Config {
        config_with_pow(0)
    }

    fn config_with_pow(bits: usize) -> GoldilocksBlake3Config {
        GoldilocksBlake3Config::new(
            CommitmentParameters {
                log_blowup: 1,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 64,
                commit_proof_of_work_bits: bits,
                query_proof_of_work_bits: bits,
            },
        )
    }

    fn calls() -> AddCalls {
        AddCalls {
            calls: vec![(10, 5), (30, 20), (100, 100), (8000, 10000)],
        }
    }

    fn claims() -> Vec<Vec<Val>> {
        let f = Val::from_u32;
        vec![
            vec![f(1), f(10), f(5), f(15)],
            vec![f(1), f(30), f(20), f(50)],
            vec![f(1), f(100), f(100), f(200)],
            vec![f(1), f(8000), f(10000), f(18000)],
        ]
    }

    fn rows(trace: &RowMajorMatrix<Val>, range: std::ops::Range<usize>) -> RowMajorMatrix<Val> {
        RowMajorMatrix::new(
            trace.values[range.start * ADD_WIDTH..range.end * ADD_WIDTH].to_vec(),
            ADD_WIDTH,
        )
    }

    /// The u32-add rows split in two; the byte table — pulled by rows of
    /// both shards — lives whole in shard 0 and is inactive in shard 1.
    fn two_shards(
        system: &System<GoldilocksBlake3Config>,
    ) -> Vec<ShardInput<GoldilocksBlake3Config>> {
        let full = calls().witness(system);
        let byte_table = full.traces[0].clone();
        let add = &full.traces[1];
        assert_eq!(add.height(), 4);
        let claims = claims();
        let shard_0 = SystemWitness::from_stage_1(vec![byte_table, rows(add, 0..2)], system);
        let shard_1 = SystemWitness::from_stage_1(
            vec![RowMajorMatrix::new(vec![], 1), rows(add, 2..4)],
            system,
        );
        vec![
            ShardInput {
                claims: claims[0..2].to_vec(),
                witness: shard_0,
            },
            ShardInput {
                claims: claims[2..4].to_vec(),
                witness: shard_1,
            },
        ]
    }

    #[test]
    fn two_shards_verify_and_round_trip() {
        let (system, key) = byte_system(config());
        let batch = system.prove_batch(&key, two_shards(&system), vec![]);
        assert_eq!(batch.proofs.len(), 2);
        assert!(batch.proofs[0].active[0], "byte table active in shard 0");
        assert!(!batch.proofs[1].active[0], "byte table inactive in shard 1");
        system.verify_batch(&batch).unwrap();

        let bytes = batch.to_bytes().unwrap();
        let decoded = BatchProof::<GoldilocksBlake3Config>::from_bytes(&bytes).unwrap();
        system.verify_batch(&decoded).unwrap();
    }

    #[test]
    fn regenerated_shards_prove_the_same_batch() {
        let (system, key) = byte_system(config());
        let retained = system.prove_batch(&key, two_shards(&system), vec![]);
        let claims: Vec<_> = two_shards(&system).into_iter().map(|s| s.claims).collect();
        let mut builds = 0;
        let regenerated = system
            .prove_batch_with(&key, &claims, vec![], Retention::Regenerate, |shard| {
                builds += 1;
                two_shards(&system).swap_remove(shard).witness
            })
            .unwrap();
        assert_eq!(builds, 4, "each shard is built once per round");
        assert_eq!(
            regenerated.to_bytes().unwrap(),
            retained.to_bytes().unwrap()
        );
        system.verify_batch(&regenerated).unwrap();
    }

    #[test]
    fn shape_only_shards_prove_the_same_batch() {
        let (system, key) = byte_system(config());
        let expected = system.prove_batch(&key, two_shards(&system), vec![]);
        let claims: Vec<_> = two_shards(&system).into_iter().map(|s| s.claims).collect();
        let shape = |shard: usize| {
            let witness = two_shards(&system).swap_remove(shard).witness;
            SystemWitness {
                lookups: witness
                    .lookups
                    .iter()
                    .map(crate::lookup::LookupValues::shape)
                    .collect(),
                traces: witness.traces,
            }
        };
        for retention in [Retention::Retain, Retention::Regenerate] {
            let actual = system
                .prove_batch_with(&key, &claims, vec![], retention, shape)
                .unwrap();
            assert_eq!(actual.to_bytes().unwrap(), expected.to_bytes().unwrap());
        }
    }

    #[test]
    fn positive_proof_of_work_batches_are_reproducible() {
        // With a grind in every shard's opening, the proof bytes must still
        // not depend on which policy built the batch or on the run.
        let (system, key) = byte_system(config_with_pow(6));
        let claims: Vec<_> = two_shards(&system).into_iter().map(|s| s.claims).collect();
        let prove = |retention| {
            system
                .prove_batch_with(&key, &claims, vec![], retention, |shard| {
                    two_shards(&system).swap_remove(shard).witness
                })
                .unwrap()
                .to_bytes()
                .unwrap()
        };
        let first = prove(Retention::Regenerate);
        assert_eq!(first, prove(Retention::Regenerate));
        assert_eq!(first, prove(Retention::Retain));
        let batch = BatchProof::<GoldilocksBlake3Config>::from_bytes(&first).unwrap();
        system.verify_batch(&batch).unwrap();
    }

    #[test]
    fn regenerated_shard_must_match_its_header() {
        let (system, key) = byte_system(config());
        let claims: Vec<_> = two_shards(&system).into_iter().map(|s| s.claims).collect();
        let mut round = [0usize; 2];
        let result =
            system.prove_batch_with(&key, &claims, vec![], Retention::Regenerate, |shard| {
                round[shard] += 1;
                // Shard 1 comes back with different rows in round two.
                let source = if shard == 1 && round[shard] == 2 {
                    0
                } else {
                    shard
                };
                two_shards(&system).swap_remove(source).witness
            });
        assert_eq!(result.err(), Some(ProveError::HeaderMismatch { shard: 1 }));
    }

    #[test]
    fn shard_residuals_are_nonzero_and_cancel() {
        let (system, key) = byte_system(config());
        let batch = system.prove_batch(&key, two_shards(&system), vec![]);
        let r0 = system
            .verify_batch_shard(&batch.preamble, &[], 0, &batch.proofs[0])
            .unwrap();
        let r1 = system
            .verify_batch_shard(&batch.preamble, &[], 1, &batch.proofs[1])
            .unwrap();
        assert_ne!(r0, <ExtVal as p3_field::PrimeCharacteristicRing>::ZERO);
        assert_ne!(r1, <ExtVal as p3_field::PrimeCharacteristicRing>::ZERO);
        assert_eq!(r0 + r1, <ExtVal as p3_field::PrimeCharacteristicRing>::ZERO);
    }

    #[test]
    fn a_shard_is_not_a_standalone_proof() {
        let (system, key) = byte_system(config());
        let shards = two_shards(&system);
        let batch = system.prove_batch(&key, shards, vec![]);
        let claims = claims();
        let shard_0_claims: Vec<&[Val]> = claims[0..2].iter().map(Vec::as_slice).collect();
        assert!(matches!(
            system.verify_multiple_claims(&shard_0_claims, &batch.proofs[0]),
            Err(VerificationError::UnbalancedChannel)
        ));
    }

    #[test]
    fn batch_of_one_is_a_distinct_protocol() {
        let (system, key) = byte_system(config());
        let witness = calls().witness(&system);
        let claims = claims();
        let batch = system.prove_batch(
            &key,
            vec![ShardInput {
                claims: claims.clone(),
                witness,
            }],
            vec![],
        );
        system.verify_batch(&batch).unwrap();
        let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
        // Balanced on its own, but proven under the batch transcript: the
        // single-proof verifier derives different challenges and rejects.
        assert!(
            system
                .verify_multiple_claims(&claim_refs, &batch.proofs[0])
                .is_err()
        );
    }

    #[test]
    fn messages_stand_in_for_claims() {
        let (system, key) = byte_system(config());
        let mut shards = two_shards(&system);
        let moved: Vec<Vec<Val>> = std::mem::take(&mut shards[1].claims);
        let messages = moved.into_iter().map(BatchMessage::push).collect();
        let batch = system.prove_batch(&key, shards, messages);
        assert!(batch.preamble.headers[1].claims.is_empty());
        system.verify_batch(&batch).unwrap();
    }

    #[test]
    fn opposite_messages_cancel() {
        let (system, key) = byte_system(config());
        let f = Val::from_u32;
        let args = vec![f(7), f(8), f(9)];
        let messages = vec![BatchMessage::push(args.clone()), BatchMessage::pull(args)];
        let batch = system.prove_batch(&key, two_shards(&system), messages);
        system.verify_batch(&batch).unwrap();
    }

    #[test]
    fn statement_fixes_claims_and_messages() {
        let (system, key) = byte_system(config());
        let f = Val::from_u32;
        let args = vec![f(7), f(8), f(9)];
        let messages = vec![BatchMessage::push(args.clone()), BatchMessage::pull(args)];
        let batch = system.prove_batch(&key, two_shards(&system), messages.clone());
        let claims: Vec<&[Val]> = batch
            .preamble
            .headers
            .iter()
            .flat_map(|header| header.claims.iter().map(Vec::as_slice))
            .collect();
        system
            .verify_batch_statement(&claims, &messages, &batch)
            .unwrap();

        let mut swapped = messages.clone();
        swapped.swap(0, 1);
        assert!(matches!(
            system.verify_batch_statement(&claims, &swapped, &batch),
            Err(VerificationError::InvalidMessages)
        ));
        assert!(matches!(
            system.verify_batch_statement(&claims, &messages[..1], &batch),
            Err(VerificationError::InvalidMessages)
        ));
        assert!(matches!(
            system.verify_batch_statement(&claims[..claims.len() - 1], &messages, &batch),
            Err(VerificationError::InvalidClaim)
        ));
    }

    #[test]
    fn messages_bytes_round_trip_and_match_the_proof_encoding() {
        let (system, key) = byte_system(config());
        let f = Val::from_u32;
        let args = vec![f(7), f(8), f(9)];
        let messages = vec![BatchMessage::push(args.clone()), BatchMessage::pull(args)];
        let batch = system.prove_batch(&key, two_shards(&system), messages.clone());
        let bytes = BatchMessage::list_to_bytes(&messages).unwrap();
        assert!(
            BatchMessage::<GoldilocksBlake3Config>::list_from_bytes(&bytes).unwrap() == messages
        );
        let headers = encode_to_vec(
            &batch.preamble.headers,
            Proof::<GoldilocksBlake3Config>::serde_config(),
        )
        .unwrap();
        let proof_bytes = batch.to_bytes().unwrap();
        assert_eq!(
            &proof_bytes[headers.len()..headers.len() + bytes.len()],
            bytes.as_slice()
        );
        let mut trailing = bytes;
        trailing.push(0);
        assert!(BatchMessage::<GoldilocksBlake3Config>::list_from_bytes(&trailing).is_err());
    }

    #[test]
    fn rejects_unbalanced_message() {
        let (system, key) = byte_system(config());
        let f = Val::from_u32;
        let messages = vec![BatchMessage::push(vec![f(7), f(8), f(9)])];
        let batch = system.prove_batch(&key, two_shards(&system), messages);
        assert!(matches!(
            system.verify_batch(&batch),
            Err(VerificationError::UnbalancedBatch)
        ));
    }

    #[test]
    fn rejects_message_added_after_proving() {
        let (system, key) = byte_system(config());
        let mut batch = system.prove_batch(&key, two_shards(&system), vec![]);
        let f = Val::from_u32;
        let args = vec![f(7), f(8), f(9)];
        // The pair is balanced, but the challenges were sampled without it.
        batch
            .preamble
            .messages
            .push(BatchMessage::push(args.clone()));
        batch.preamble.messages.push(BatchMessage::pull(args));
        assert!(system.verify_batch(&batch).is_err());
    }

    #[test]
    fn rejects_reordered_and_missing_shards() {
        let (system, key) = byte_system(config());
        let batch = system.prove_batch(&key, two_shards(&system), vec![]);

        let mut swapped = batch.clone();
        swapped.proofs.swap(0, 1);
        assert!(matches!(
            system.verify_batch(&swapped),
            Err(VerificationError::BatchShapeMismatch)
        ));

        let mut truncated = batch.clone();
        truncated.proofs.pop();
        assert!(matches!(
            system.verify_batch(&truncated),
            Err(VerificationError::BatchShapeMismatch)
        ));

        let mut headerless = batch;
        headerless.preamble.headers.pop();
        assert!(matches!(
            system.verify_batch(&headerless),
            Err(VerificationError::BatchShapeMismatch)
        ));
    }

    #[test]
    fn rejects_tampered_header_claim() {
        let (system, key) = byte_system(config());
        let mut batch = system.prove_batch(&key, two_shards(&system), vec![]);
        batch.preamble.headers[1].claims[0][3] += Val::ONE;
        assert!(system.verify_batch(&batch).is_err());
    }

    #[test]
    fn rejects_tampered_residual() {
        let (system, key) = byte_system(config());
        let mut batch = system.prove_batch(&key, two_shards(&system), vec![]);
        let last = batch.proofs[0].intermediate_accumulators.len() - 1;
        batch.proofs[0].intermediate_accumulators[last] +=
            <ExtVal as p3_field::PrimeCharacteristicRing>::ONE;
        assert!(system.verify_batch(&batch).is_err());
    }

    fn pack_le_u64s(words: [u64; 4]) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, word) in words.into_iter().enumerate() {
            out[i * 8..(i + 1) * 8].copy_from_slice(&word.to_le_bytes());
        }
        out
    }

    fn single_circuit_quad_system(
        cap_height: usize,
    ) -> (
        System<GoldilocksBlake3Config>,
        ProverKey<GoldilocksBlake3Config>,
    ) {
        use crate::expr::Expr;
        use crate::system::CircuitInputs;

        let cfg = GoldilocksBlake3Config::new(
            CommitmentParameters {
                log_blowup: 1,
                cap_height,
            },
            FriParameters {
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: 16,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 0,
            },
        );
        let a = Expr::main(0);
        let b = Expr::main(1);
        System::new(
            cfg,
            [CircuitInputs {
                main_width: 2,
                preprocessed: None,
                constraints: vec![a.clone() * a - b],
                ext_constraints: vec![],
                lookups: vec![],
                lookup_group_size: 1,
            }],
        )
    }

    fn quad_trace(log_degree: usize) -> RowMajorMatrix<Val> {
        let rows = 1usize << log_degree;
        let mut vals = Vec::with_capacity(rows * 2);
        for i in 0..rows {
            let x = Val::from_usize(i + 1);
            vals.push(x);
            vals.push(x * x);
        }
        RowMajorMatrix::new(vals, 2)
    }

    #[test]
    fn rejects_verify_batch_shard_merkle_cap_forgery() {
        use p3_symmetric::MerkleCap;

        let (system, key) = single_circuit_quad_system(0);
        let shards = vec![
            ShardInput {
                witness: SystemWitness::from_stage_1(vec![quad_trace(5)], &system),
                claims: vec![],
            },
            ShardInput {
                witness: SystemWitness::from_stage_1(vec![quad_trace(5)], &system),
                claims: vec![],
            },
        ];
        let messages_a = vec![
            BatchMessage {
                args: vec![Val::from_u64(7)],
                multiplicity: Val::from_u64(1),
            },
            BatchMessage {
                args: vec![Val::from_u64(999)],
                multiplicity: Val::from_u64(0),
            },
        ];
        let batch_a = system.prove_batch(&key, shards, messages_a);
        assert!(
            system
                .verify_batch_shard(&batch_a.preamble, &[], 0, &batch_a.proofs[0])
                .is_ok()
        );

        let r1 = batch_a.preamble.headers[1].stage_1_trace.roots()[0];
        let r_fake = pack_le_u64s([1, 5, 0, 2]);
        let mut preamble_b = batch_a.preamble.clone();
        preamble_b.headers[1].stage_1_trace = MerkleCap::new(vec![r1, r_fake]);
        preamble_b.headers[1].log_degrees = vec![7];
        preamble_b.headers[1].claims = vec![vec![Val::from_u64(999)]];
        preamble_b.messages = vec![];

        let (_, beta_a, gamma_a) = system.batch_challenger(&batch_a.preamble);
        let (_, beta_b, gamma_b) = system.batch_challenger(&preamble_b);
        assert_eq!((beta_a, gamma_a), (beta_b, gamma_b));

        assert!(matches!(
            system.verify_batch_shard(&preamble_b, &[], 0, &batch_a.proofs[0]),
            Err(VerificationError::BatchShapeMismatch)
        ));
    }

    #[test]
    fn rejects_verify_batch_merkle_cap_preamble_forgery() {
        use p3_symmetric::MerkleCap;

        let (system, key) = single_circuit_quad_system(0);
        let shards = vec![
            ShardInput {
                witness: SystemWitness::from_stage_1(vec![quad_trace(5)], &system),
                claims: vec![],
            },
            ShardInput {
                witness: SystemWitness::from_stage_1(vec![quad_trace(5)], &system),
                claims: vec![],
            },
        ];
        let messages_a = vec![
            BatchMessage {
                args: vec![Val::from_u64(5)],
                multiplicity: Val::from_u64(0),
            },
            BatchMessage {
                args: vec![Val::from_u64(0)],
                multiplicity: Val::from_u64(0),
            },
        ];
        let batch_a = system.prove_batch(&key, shards, messages_a);
        system.verify_batch(&batch_a).unwrap();

        let r1 = batch_a.preamble.headers[1].stage_1_trace.roots()[0];
        let forged_cap = MerkleCap::new(vec![r1, pack_le_u64s([1, 5, 0, 2])]);
        let mut batch_b = batch_a.clone();
        batch_b.preamble.headers[1].stage_1_trace = forged_cap.clone();
        batch_b.proofs[1].commitments.stage_1_trace = forged_cap;
        batch_b.preamble.messages = vec![BatchMessage {
            args: vec![],
            multiplicity: Val::from_u64(0),
        }];

        let (_, beta_a, gamma_a) = system.batch_challenger(&batch_a.preamble);
        let (_, beta_b, gamma_b) = system.batch_challenger(&batch_b.preamble);
        assert_eq!((beta_a, gamma_a), (beta_b, gamma_b));

        assert!(matches!(
            system.verify_batch(&batch_b),
            Err(VerificationError::BatchShapeMismatch)
        ));
        assert!(matches!(
            system.verify_shape(&batch_b.proofs[1]),
            Err(VerificationError::InvalidProofShape)
        ));
    }

    #[test]
    fn rejects_merkle_cap_grinding_and_truncation() {
        use p3_fri::verifier::FriError;
        use p3_merkle_tree::MerkleTreeError;
        use p3_symmetric::MerkleCap;

        let (system, key) = single_circuit_quad_system(0);
        let proof = system.prove_multiple_claims(
            &key,
            &[],
            SystemWitness::from_stage_1(vec![quad_trace(4)], &system),
        );
        system.verify_multiple_claims(&[], &proof).unwrap();

        let inflate = |cap: &MerkleCap<Val, [u8; 32]>| {
            let mut roots = cap.roots().to_vec();
            roots.push([0xA5; 32]);
            MerkleCap::new(roots)
        };

        let mut bad_s1 = proof.clone();
        bad_s1.commitments.stage_1_trace = inflate(&proof.commitments.stage_1_trace);
        assert!(matches!(
            system.verify_multiple_claims(&[], &bad_s1),
            Err(VerificationError::InvalidProofShape)
        ));

        let mut bad_s2 = proof.clone();
        bad_s2.commitments.stage_2_trace = inflate(&proof.commitments.stage_2_trace);
        assert!(matches!(
            system.verify_multiple_claims(&[], &bad_s2),
            Err(VerificationError::InvalidProofShape)
        ));

        let mut bad_q = proof.clone();
        bad_q.commitments.quotient_chunks = inflate(&proof.commitments.quotient_chunks);
        assert!(matches!(
            system.verify_multiple_claims(&[], &bad_q),
            Err(VerificationError::InvalidProofShape)
        ));

        let mut bad_fri = proof.clone();
        bad_fri.opening_proof.commit_phase_commits[0] =
            inflate(&proof.opening_proof.commit_phase_commits[0]);
        assert!(matches!(
            system.verify_multiple_claims(&[], &bad_fri),
            Err(VerificationError::InvalidOpeningArgument(
                FriError::CommitPhaseMmcsError(MerkleTreeError::CapMismatch)
            ))
        ));

        let zero_cap: MerkleCap<Val, [u8; 32]> = decode_from_slice(
            &encode_to_vec(Vec::<[u8; 32]>::new(), bincode::config::standard()).unwrap(),
            bincode::config::standard(),
        )
        .unwrap()
        .0;
        let r0 = proof.commitments.stage_1_trace.roots()[0];
        let three_cap: MerkleCap<Val, [u8; 32]> = decode_from_slice(
            &encode_to_vec(vec![r0, [1u8; 32], [2u8; 32]], bincode::config::standard()).unwrap(),
            bincode::config::standard(),
        )
        .unwrap()
        .0;
        for weird_cap in [zero_cap, three_cap] {
            let mut p1 = proof.clone();
            p1.commitments.stage_1_trace = weird_cap.clone();
            assert!(matches!(
                system.verify_multiple_claims(&[], &p1),
                Err(VerificationError::InvalidProofShape)
            ));
            let mut pf = proof.clone();
            pf.opening_proof.commit_phase_commits[0] = weird_cap;
            assert!(matches!(
                system.verify_multiple_claims(&[], &pf),
                Err(VerificationError::InvalidOpeningArgument(
                    FriError::CommitPhaseMmcsError(MerkleTreeError::CapMismatch)
                ))
            ));
        }

        #[cfg(not(feature = "cuda"))]
        {
            let (sys1, key1) = single_circuit_quad_system(1);
            let proof1 = sys1.prove_multiple_claims(
                &key1,
                &[],
                SystemWitness::from_stage_1(vec![quad_trace(4)], &sys1),
            );
            sys1.verify_multiple_claims(&[], &proof1).unwrap();
            assert_eq!(proof1.commitments.stage_1_trace.num_roots(), 2);

            let trunc_s1 = MerkleCap::new(vec![proof1.commitments.stage_1_trace.roots()[0]]);
            let mut p_trunc = proof1.clone();
            p_trunc.commitments.stage_1_trace = trunc_s1;
            assert!(matches!(
                sys1.verify_multiple_claims(&[], &p_trunc),
                Err(VerificationError::InvalidProofShape)
            ));

            let fri_roots = proof1.opening_proof.commit_phase_commits[0]
                .roots()
                .to_vec();
            let mut p_fri_trunc = proof1.clone();
            p_fri_trunc.opening_proof.commit_phase_commits[0] = MerkleCap::new(vec![fri_roots[0]]);
            assert!(matches!(
                sys1.verify_multiple_claims(&[], &p_fri_trunc),
                Err(VerificationError::InvalidOpeningArgument(
                    FriError::CommitPhaseMmcsError(MerkleTreeError::CapMismatch)
                ))
            ));

            let mut p_fri_infl = proof1;
            p_fri_infl.opening_proof.commit_phase_commits[0] =
                MerkleCap::new(vec![fri_roots[0], fri_roots[1], [0x11; 32], [0x22; 32]]);
            assert!(matches!(
                sys1.verify_multiple_claims(&[], &p_fri_infl),
                Err(VerificationError::InvalidOpeningArgument(
                    FriError::CommitPhaseMmcsError(MerkleTreeError::CapMismatch)
                ))
            ));
        }
    }

    #[test]
    fn rejects_invalid_non_target_shard_preamble_dimensions() {
        let (system, key) = byte_system(config());
        let batch = system.prove_batch(&key, two_shards(&system), vec![]);
        let _ = system
            .verify_batch_shard(&batch.preamble, &[], 0, &batch.proofs[0])
            .unwrap();

        let mut bad_prep = batch.preamble.clone();
        bad_prep.headers[1].active[0] = true;
        bad_prep.headers[1].log_degrees.insert(0, 4);
        assert!(matches!(
            system.verify_batch_shard(&bad_prep, &[], 0, &batch.proofs[0]),
            Err(VerificationError::BatchShapeMismatch)
        ));

        let mut bad_deg = batch.preamble;
        bad_deg.headers[1].log_degrees[0] =
            u8::try_from(system.config.max_log_degree() + 1).unwrap();
        assert!(matches!(
            system.verify_batch_shard(&bad_deg, &[], 0, &batch.proofs[0]),
            Err(VerificationError::BatchShapeMismatch)
        ));
    }

    type ExtVal = <GoldilocksBlake3Config as StarkGenericConfig>::Challenge;

    mod pinned {
        use super::*;
        use crate::types::GoldilocksBlake3V6Config;

        type V6 = GoldilocksBlake3V6Config;
        type ExtVal = crate::types::ExtVal3;

        fn v6(pinning: bool) -> V6 {
            V6::new(
                CommitmentParameters {
                    log_blowup: 1,
                    cap_height: 0,
                },
                FriParameters {
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    num_queries: 64,
                    commit_proof_of_work_bits: 0,
                    query_proof_of_work_bits: 0,
                },
            )
            .with_stage_1_pinning(pinning)
        }

        fn shards(system: &System<V6>) -> Vec<ShardInput<V6>> {
            let full = calls().witness(system);
            let byte_table = full.traces[0].clone();
            let add = &full.traces[1];
            let claims = claims();
            vec![
                ShardInput {
                    claims: claims[0..2].to_vec(),
                    witness: SystemWitness::from_stage_1(vec![byte_table, rows(add, 0..2)], system),
                },
                ShardInput {
                    claims: claims[2..4].to_vec(),
                    witness: SystemWitness::from_stage_1(
                        vec![RowMajorMatrix::new(vec![], 1), rows(add, 2..4)],
                        system,
                    ),
                },
            ]
        }

        fn batch() -> (System<V6>, BatchProof<V6>) {
            let (system, key) = byte_system(v6(true));
            let batch = system.prove_batch(&key, shards(&system), vec![]);
            (system, batch)
        }

        #[test]
        fn pinned_batch_verifies_and_round_trips() {
            let (system, batch) = batch();
            assert_eq!(batch.pinned.len(), 2);
            for (header, pins) in batch.preamble.headers.iter().zip(&batch.pinned) {
                let active: Vec<usize> = (0..header.active.len())
                    .filter(|&ci| header.active[ci])
                    .collect();
                assert_eq!(pins.len(), active.len());
                for (row, &ci) in pins.iter().zip(&active) {
                    assert_eq!(row.len(), system.pinned_width(ci));
                }
            }
            system.verify_batch(&batch).unwrap();
            let bytes = batch.to_bytes().unwrap();
            let decoded = BatchProof::<V6>::from_bytes(&bytes).unwrap();
            assert_eq!(decoded.pinned, batch.pinned);
            system.verify_batch(&decoded).unwrap();
            let r0 = system
                .verify_batch_shard(&batch.preamble, &batch.pinned, 0, &batch.proofs[0])
                .unwrap();
            let r1 = system
                .verify_batch_shard(&batch.preamble, &batch.pinned, 1, &batch.proofs[1])
                .unwrap();
            assert_eq!(r0 + r1, <ExtVal as p3_field::PrimeCharacteristicRing>::ZERO);
        }

        #[test]
        fn regenerated_pinned_shards_prove_the_same_batch() {
            let (system, key) = byte_system(v6(true));
            let retained = system.prove_batch(&key, shards(&system), vec![]);
            let claims: Vec<_> = shards(&system).into_iter().map(|s| s.claims).collect();
            let mut builds = 0;
            let regenerated = system
                .prove_batch_with(&key, &claims, vec![], Retention::Regenerate, |shard| {
                    builds += 1;
                    shards(&system).swap_remove(shard).witness
                })
                .unwrap();
            assert_eq!(
                builds, 6,
                "each shard is built in rounds one, pinning and two"
            );
            assert_eq!(
                regenerated.to_bytes().unwrap(),
                retained.to_bytes().unwrap()
            );
        }

        #[test]
        fn unpinned_traces_are_capped_below_the_two_adicity() {
            use crate::types::{V6_UNPINNED_MAX_LOG_LDE_HEIGHT, v6_max_log_degree};
            assert_eq!(V6_UNPINNED_MAX_LOG_LDE_HEIGHT, 31);
            assert_eq!(v6_max_log_degree(2, false), 29);
            assert_eq!(v6_max_log_degree(4, false), 27);
            assert_eq!(v6_max_log_degree(2, true), 30);
            assert_eq!(v6_max_log_degree(4, true), 28);
            assert_eq!(v6(false).max_log_degree(), 30);
            assert_eq!(v6(true).max_log_degree(), 31);
            assert_eq!(v6(true).with_stage_1_pinning(false).max_log_degree(), 30);

            let (system, key) = byte_system(v6(false));
            let batch = system.prove_batch(&key, shards(&system), vec![]);
            system.verify_batch(&batch).unwrap();
            let cap = system.config.max_log_degree();
            assert!(cap < v6(true).max_log_degree());
            let mut tall = batch.preamble.clone();
            tall.headers[0].log_degrees[0] = u8::try_from(cap + 1).unwrap();
            assert!(matches!(
                system.verify_batch_shard(&tall, &[], 0, &batch.proofs[0]),
                Err(VerificationError::BatchShapeMismatch)
            ));
        }

        #[test]
        fn row_budget_bounds_the_headers() {
            use crate::config::BatchRowBudget;
            let (mut system, batch) = batch();
            let mut rows = 0u128;
            let mut lookup_rows = 0u128;
            for header in &batch.preamble.headers {
                let active = header
                    .active
                    .iter()
                    .enumerate()
                    .filter_map(|(ci, &is_active)| is_active.then_some(ci));
                for (ci, &log_degree) in active.zip(&header.log_degrees) {
                    rows += 1u128 << log_degree;
                    lookup_rows += (1u128 << log_degree) * system.circuits[ci].num_lookups as u128;
                }
            }
            assert!(rows > 0 && lookup_rows > 0);
            let exact = BatchRowBudget { rows, lookup_rows };
            system.config = system.config.with_batch_row_budget(Some(exact));
            system.verify_batch(&batch).unwrap();
            for budget in [
                BatchRowBudget {
                    rows: rows - 1,
                    ..exact
                },
                BatchRowBudget {
                    lookup_rows: lookup_rows - 1,
                    ..exact
                },
            ] {
                system.config = system.config.with_batch_row_budget(Some(budget));
                assert!(matches!(
                    system.verify_batch(&batch),
                    Err(VerificationError::BatchShapeMismatch)
                ));
            }
            system.config = system.config.with_batch_row_budget(None);
            system.verify_batch(&batch).unwrap();
        }

        #[test]
        fn rejects_tampered_pinned_values() {
            let (system, batch) = batch();
            let one = <ExtVal as p3_field::PrimeCharacteristicRing>::ONE;
            for shard in 0..batch.pinned.len() {
                for circuit in 0..batch.pinned[shard].len() {
                    for column in [0, batch.pinned[shard][circuit].len() - 1] {
                        let mut tampered = batch.clone();
                        tampered.pinned[shard][circuit][column] += one;
                        assert!(system.verify_batch(&tampered).is_err());
                    }
                }
            }
        }

        #[test]
        fn rejects_reordered_missing_or_extra_pinned_values() {
            let (system, batch) = batch();
            let mut swapped = batch.clone();
            swapped.pinned[0].swap(0, 1);
            assert!(system.verify_batch(&swapped).is_err());

            let mut columns = batch.clone();
            columns.pinned[0][1].swap(0, 1);
            assert!(system.verify_batch(&columns).is_err());

            let mut shards = batch.clone();
            shards.pinned.swap(0, 1);
            assert!(system.verify_batch(&shards).is_err());

            let mut missing = batch.clone();
            missing.pinned.pop();
            assert!(matches!(
                system.verify_batch(&missing),
                Err(VerificationError::InvalidProofShape)
            ));

            let mut none = batch.clone();
            none.pinned.clear();
            assert!(matches!(
                system.verify_batch(&none),
                Err(VerificationError::InvalidProofShape)
            ));

            let mut extra = batch;
            extra.pinned[1][0].push(<ExtVal as p3_field::PrimeCharacteristicRing>::ONE);
            assert!(matches!(
                system.verify_batch(&extra),
                Err(VerificationError::InvalidProofShape)
            ));
        }

        #[test]
        fn pinning_setting_is_domain_separated() {
            let (pinned_system, pinned_batch) = batch();
            let (plain_system, plain_key) = byte_system(v6(false));
            assert_ne!(
                pinned_system.config.challenger_seed(),
                plain_system.config.challenger_seed()
            );
            let plain_batch = plain_system.prove_batch(&plain_key, shards(&plain_system), vec![]);
            plain_system.verify_batch(&plain_batch).unwrap();
            assert!(plain_batch.pinned.is_empty());

            // A pinned proof under the unpinned system: values present.
            assert!(plain_system.verify_batch(&pinned_batch).is_err());
            // ... and with them removed, the transcripts still differ.
            let mut stripped = pinned_batch.clone();
            stripped.pinned.clear();
            assert!(plain_system.verify_batch(&stripped).is_err());
            // An unpinned proof under the pinned system.
            assert!(pinned_system.verify_batch(&plain_batch).is_err());
        }

        #[test]
        fn pinned_bytes_extend_the_unpinned_layout() {
            let (_, batch) = batch();
            let bytes = batch.to_bytes().unwrap();
            let mut plain = batch.clone();
            plain.pinned.clear();
            let plain_bytes = plain.to_bytes().unwrap();
            assert_eq!(&bytes[..plain_bytes.len()], &plain_bytes[..]);
            assert_eq!(
                &bytes[plain_bytes.len()..],
                &encode_to_vec(&batch.pinned, Proof::<V6>::serde_config()).unwrap()[..]
            );
            // An empty trailing list is not a canonical encoding.
            let mut empty = plain_bytes.clone();
            empty.extend_from_slice(&0u64.to_le_bytes());
            assert!(BatchProof::<V6>::from_bytes(&empty).is_err());
            let mut trailing = bytes;
            trailing.push(0);
            assert!(BatchProof::<V6>::from_bytes(&trailing).is_err());
        }

        #[test]
        fn a_pinning_round_witness_that_differs_is_an_error() {
            let (system, key) = byte_system(v6(true));
            let claims: Vec<_> = shards(&system).into_iter().map(|s| s.claims).collect();
            let mut round = [0usize; 2];
            let result =
                system.prove_batch_with(&key, &claims, vec![], Retention::Regenerate, |shard| {
                    round[shard] += 1;
                    if shard == 1 && round[shard] == 2 {
                        // The pinning round of shard 1 sees other rows of
                        // the same shape.
                        let add = &calls().witness(&system).traces[1];
                        SystemWitness::from_stage_1(
                            vec![RowMajorMatrix::new(vec![], 1), rows(add, 0..2)],
                            &system,
                        )
                    } else {
                        shards(&system).swap_remove(shard).witness
                    }
                });
            assert_eq!(
                result.err(),
                Some(ProveError::PinnedValuesMismatch {
                    shard: 1,
                    circuit: 1
                })
            );
        }

        #[test]
        fn shared_transcript_verifies_each_shard() {
            let (system, batch) = batch();
            let transcript = system
                .verify_batch_transcript(&batch.preamble, &batch.pinned)
                .unwrap();
            for (shard, proof) in batch.proofs.iter().enumerate() {
                assert_eq!(
                    system
                        .verify_batch_shard_from(
                            &batch.preamble,
                            &batch.pinned,
                            &transcript,
                            shard,
                            proof
                        )
                        .unwrap(),
                    system
                        .verify_batch_shard(&batch.preamble, &batch.pinned, shard, proof)
                        .unwrap()
                );
            }
        }

        #[test]
        fn externally_assembled_pins_prove_the_same_batch() {
            // A distributed prover: the shared transcript built from the
            // preamble and pins evaluated outside `batch_pins`, which every
            // shard's opening checks against its commitment.
            let (system, key) = byte_system(v6(true));
            let expected = system.prove_batch(&key, shards(&system), vec![]);
            let inputs = shards(&system);
            let claims: Vec<Vec<Vec<Val>>> = inputs.iter().map(|s| s.claims.clone()).collect();
            let stages: Vec<Stage1<V6>> = inputs
                .into_iter()
                .map(|s| system.prove_stage_1(s.witness))
                .collect();
            let preamble = BatchPreamble {
                headers: stages
                    .iter()
                    .zip(&claims)
                    .map(|(stage, claims)| stage.header(&claim_slices::<V6>(claims)))
                    .collect(),
                messages: vec![],
            };
            let pinning = system.pinning_transcript(&preamble);
            let point = pinning.point();
            let fixed = system.fixed_values_for(
                &key,
                preamble.headers.iter().map(|h| h.active.as_slice()),
                point,
            );
            let pins = BatchPins::new(
                stages
                    .iter()
                    .map(|stage| system.stage_1_pins(stage, &fixed, point))
                    .collect(),
            );
            let transcript = pinning.absorb(pins.values());
            let proofs = stages
                .into_iter()
                .enumerate()
                .map(|(shard, stage)| {
                    system
                        .prove_batch_shard(
                            &key,
                            stage,
                            &claim_slices::<V6>(&claims[shard]),
                            &transcript,
                            &pins,
                            shard,
                        )
                        .unwrap()
                })
                .collect();
            let batch = BatchProof {
                preamble,
                proofs,
                pinned: pins.into_values(),
            };
            assert_eq!(batch.to_bytes().unwrap(), expected.to_bytes().unwrap());
        }

        fn one_shard_input(system: &System<V6>) -> (Vec<Vec<Val>>, SystemWitness<Val>) {
            (claims(), calls().witness(system))
        }

        #[test]
        fn one_shard_proofs_are_pinned_batches() {
            let (system, key) = byte_system(v6(true));
            let (claims, witness) = one_shard_input(&system);
            let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
            let stage_1 = system.prove_stage_1(witness);
            let proof = system.prove_one_shard(&key, &claim_refs, stage_1).unwrap();
            assert_eq!(proof.proofs.len(), 1);
            assert_eq!(proof.pinned.len(), 1);
            system.verify_one_shard(&claim_refs, &proof).unwrap();
            let decoded = BatchProof::<V6>::from_bytes(&proof.to_bytes().unwrap()).unwrap();
            system.verify_one_shard(&claim_refs, &decoded).unwrap();

            // The same bytes as a batch of that one shard.
            let (claims_b, witness_b) = one_shard_input(&system);
            let batch = system.prove_batch(
                &key,
                vec![ShardInput {
                    claims: claims_b,
                    witness: witness_b,
                }],
                vec![],
            );
            assert_eq!(batch.to_bytes().unwrap(), proof.to_bytes().unwrap());

            assert!(matches!(
                system.verify_one_shard(&claim_refs[..3], &proof),
                Err(VerificationError::InvalidClaim)
            ));
            let mut with_message = proof.clone();
            with_message
                .preamble
                .messages
                .push(BatchMessage::push(vec![Val::ONE]));
            assert!(matches!(
                system.verify_one_shard(&claim_refs, &with_message),
                Err(VerificationError::BatchShapeMismatch)
            ));
            let two = system.prove_batch(&key, shards(&system), vec![]);
            assert!(matches!(
                system.verify_one_shard(&claim_refs, &two),
                Err(VerificationError::BatchShapeMismatch)
            ));
            // The unpinned single-proof protocol is rejected under pinning.
            assert!(matches!(
                system.verify_multiple_claims(&claim_refs, &proof.proofs[0]),
                Err(VerificationError::InvalidSystem)
            ));
        }

        #[test]
        #[should_panic(expected = "proved in batches")]
        fn single_proofs_are_refused_under_pinning() {
            let (system, key) = byte_system(v6(true));
            let (claims, witness) = one_shard_input(&system);
            let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
            system.prove_multiple_claims(&key, &claim_refs, witness);
        }

        #[test]
        fn values_from_the_commitment_are_not_evaluated_again() {
            // Values marked as evaluated from the commitment are what the
            // opening uses at `z₀`: altered ones yield a proof that the
            // verifier rejects, while unmarked ones are checked.
            let (system, key) = byte_system(v6(true));
            let (claims, witness) = one_shard_input(&system);
            let claim_refs: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
            let honest = system
                .prove_one_shard(&key, &claim_refs, system.prove_stage_1(witness))
                .unwrap();
            let mut altered = honest.pinned.clone();
            altered[0][1][0] += <ExtVal as p3_field::PrimeCharacteristicRing>::ONE;
            let transcript = system.pinning_transcript(&honest.preamble).absorb(&altered);
            let prove = |pins: &BatchPins<ExtVal>| {
                let (_, witness) = one_shard_input(&system);
                system.prove_batch_shard(
                    &key,
                    system.prove_stage_1(witness),
                    &claim_refs,
                    &transcript,
                    pins,
                    0,
                )
            };
            let trusted = BatchPins::with_provenance(altered.clone(), vec![true]);
            let proof = prove(&trusted).unwrap();
            let forged = BatchProof {
                preamble: honest.preamble.clone(),
                proofs: vec![proof],
                pinned: altered.clone(),
            };
            assert!(system.verify_batch(&forged).is_err());
            assert_eq!(
                prove(&BatchPins::new(altered)).err(),
                Some(ProveError::PinnedValuesMismatch {
                    shard: 0,
                    circuit: 1
                })
            );
        }

        #[test]
        fn spilled_pinned_batches_match_in_memory_ones() {
            let dir = std::env::temp_dir().join(format!(
                "multi-stark-pinned-spill-{}-{:?}",
                std::process::id(),
                std::thread::current().id()
            ));
            std::fs::create_dir_all(&dir).unwrap();
            let (system, key) = byte_system(v6(true));
            let expected = system.prove_batch(&key, shards(&system), vec![]);
            let (spilled, spilled_key) = byte_system(v6(true).with_disk_spill(&dir));
            let claims: Vec<_> = shards(&spilled).into_iter().map(|s| s.claims).collect();
            for retention in [Retention::Retain, Retention::Regenerate] {
                let batch = spilled
                    .prove_batch_with(&spilled_key, &claims, vec![], retention, |shard| {
                        shards(&spilled).swap_remove(shard).witness
                    })
                    .unwrap();
                assert_eq!(batch.to_bytes().unwrap(), expected.to_bytes().unwrap());
            }
            std::fs::remove_dir_all(&dir).ok();
        }

        #[cfg(feature = "cuda")]
        #[test]
        #[ignore = "requires a CUDA GPU; verifies truncated stage-1 Merkle retention in multi-shard batches"]
        fn cuda_regenerate_with_truncated_tree_matches_retain_and_detects_tampering() {
            // Build enough rows (> 2^18 LDE cells per shard) so CUDA commits the
            // stage-1 Merkle tree on GPU and Round 2 reuses the truncated tree.
            let num_calls = 32_768usize;
            let add_calls = AddCalls {
                calls: (0..num_calls)
                    .map(|i| {
                        let a = u32::try_from((i * 17 + 3) & 0xFFFF).unwrap();
                        let b = u32::try_from((i * 31 + 5) & 0xFFFF).unwrap();
                        (a, b)
                    })
                    .collect(),
            };
            let (system, key) = byte_system(v6(false));
            let full = add_calls.witness(&system);
            let byte_table = full.traces[0].clone();
            let add = &full.traces[1];
            let half = add.height() / 2;
            let claims_all: Vec<Vec<Val>> = add_calls
                .calls
                .iter()
                .map(|&(a, b)| {
                    vec![
                        Val::from_u32(1),
                        Val::from_u32(a),
                        Val::from_u32(b),
                        Val::from_u32(a.wrapping_add(b)),
                    ]
                })
                .collect();
            let shard_claims = vec![claims_all[..half].to_vec(), claims_all[half..].to_vec()];
            let make_witness = |shard: usize| {
                if shard == 0 {
                    SystemWitness::from_stage_1(
                        vec![byte_table.clone(), rows(add, 0..half)],
                        &system,
                    )
                } else {
                    SystemWitness::from_stage_1(
                        vec![
                            RowMajorMatrix::new(vec![], 1),
                            rows(add, half..add.height()),
                        ],
                        &system,
                    )
                }
            };

            let retained = system
                .prove_batch_with(&key, &shard_claims, vec![], Retention::Retain, make_witness)
                .unwrap();
            let regenerated = system
                .prove_batch_with(
                    &key,
                    &shard_claims,
                    vec![],
                    Retention::Regenerate,
                    make_witness,
                )
                .unwrap();
            system.verify_batch(&retained).unwrap();
            system.verify_batch(&regenerated).unwrap();
            assert_eq!(
                regenerated.to_bytes().unwrap(),
                retained.to_bytes().unwrap(),
                "Regenerate with truncated stage-1 tree must be bit-identical to Retain"
            );

            // Mutate 1 cell of shard 0 in Round 2 (in the shorter injected byte
            // table matrix) and confirm the spot-check catches it as HeaderMismatch.
            let mut round2_calls = [0usize; 2];
            let tampered = system.prove_batch_with(
                &key,
                &shard_claims,
                vec![],
                Retention::Regenerate,
                |shard| {
                    let count = round2_calls[shard];
                    round2_calls[shard] += 1;
                    let mut w = make_witness(shard);
                    if shard == 0 && count == 1 {
                        w.traces[0].values[0] += Val::ONE;
                    }
                    w
                },
            );
            assert_eq!(
                tampered.err(),
                Some(ProveError::HeaderMismatch { shard: 0 })
            );
        }
    }
}
