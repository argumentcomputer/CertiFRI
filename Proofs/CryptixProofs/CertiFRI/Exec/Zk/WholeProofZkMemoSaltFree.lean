import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoResidRun

/-!
# The challenges of the memoized prover's stream run do not depend on the salts

A salt enters the memoized prover only as a salt row of a committed tree. Two salted trees of the
same matrices on different salt tapes have the same dimensions, so their commitments query at the
same steps, with leaf inputs of the same domain as the differing keys, and compute equal digests
and node tables from equal answers. Everything else in the challenge prefix is the same
computation of these results. Hence the challenge prefixes on two salt tapes have the same
skeleton with equal results (`skel_chalPrefixMO_salts`).

A stream run answers every query by the next element of the stream, whatever its key, so stream
runs of computations with the same skeleton have related results (`Skel.streamRun`). The challenge
prefix `streamPrefix` of the stream run of `chalPrefixMO dummy` therefore does not depend on the
salt tapes (`streamPrefix_salts_eq`), and on the event that the stream run on the salt tapes
`saltsOf σ` has fresh queries, it carries the challenges `streamChal` of the stream run
(`streamChal_eq_streamPrefix`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Stream runs of skeletons -/

section Stream

variable {R : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop}

/-- **Stream runs of computations with the same skeleton have related results**: both read the
same answers in the same order. -/
theorem Skel.streamRun {α β : Type} {Res : α → β → Prop} (d0 : Digest) :
    ∀ {c₁ : OracleComp ByteAns α} {c₂ : OracleComp ByteAns β}, Skel R Res c₁ c₂ →
      ∀ (ω : List Digest) (l₁ l₂ : Log ByteAns),
        Res (Cryptix.CertiFRI.Oracle.streamRun d0 c₁ ω l₁).1 (Cryptix.CertiFRI.Oracle.streamRun d0 c₂ ω l₂).1
  | .pure _, .pure _, h, _, _, _ => h
  | .queryBind _ _, .queryBind _ _, h, ω, _, _ =>
    Skel.streamRun d0 (h.2 (ω.headD d0)) ω.tail _ _
  | .pure _, .queryBind _ _, h, _, _, _ => h.elim
  | .queryBind _ _, .pure _, h, _, _, _ => h.elim

theorem Skel.bind_same {α β : Type} {c c' : OracleComp ByteAns α}
    {g g' : α → OracleComp ByteAns β} (h : Skel R (· = ·) c c')
    (hg : ∀ a, Skel R (· = ·) (g a) (g' a)) : Skel R (· = ·) (c.bind g) (c'.bind g') :=
  h.bind fun a _ hab => by
    subst hab
    exact hg a

end Stream

/-! ## Commitments on two salt tapes -/

section Salts

variable (sep : DomainSep)

/-- **Salted commitments of the same matrices on two salt tapes have the same skeleton**, with
equal results. -/
theorem skel_saltedCommitTO_salts {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt salt' : SaltTape) :
    Skel (LeafRel sep) (· = ·) (saltedCommitTO sep enc ms salt)
      (saltedCommitTO sep enc ms salt') := by
  have hds : dimsOf (saltedMats ms salt) = dimsOf (saltedMats ms salt') := by
    rw [dimsOf_saltedMats, dimsOf_saltedMats]
  unfold saltedCommitTO
  rw [hds]
  exact skel_nodeFromTO sep enc hds _ 0 0

variable (alg : HidingAlg) (salts salts' : HidingSalts)

theorem skel_starkRunMO_salts (pk : ProvingKey) (claims : Claims) :
    Skel (LeafRel .v6ZkSingle) (· = ·) (starkRunMO pk alg salts claims)
      (starkRunMO pk alg salts' claims) := by
  unfold starkRunMO
  refine (skel_saltedCommitTO_salts _ _ _ _ _).bind_same fun _ => ?_
  refine (skel_refl (leafRel_refl _) _).bind_same fun _ => ?_
  refine (skel_saltedCommitTO_salts _ _ _ _ _).bind_same fun _ => ?_
  refine (skel_refl (leafRel_refl _) _).bind_same fun _ => ?_
  refine (skel_saltedCommitTO_salts _ _ _ _ _).bind_same fun _ => ?_
  exact skel_refl (leafRel_refl _) _

theorem skel_friStepMO_salts (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    Skel (LeafRel .v6ZkSingle) (· = ·) (friStepMO alg salts ch sched bits fuel i r)
      (friStepMO alg salts' ch sched bits fuel i r) := by
  unfold friStepMO
  exact (skel_saltedCommitTO_salts _ _ _ _ _).bind_same fun _ => skel_refl (leafRel_refl _) _

theorem skel_friRunMO_salts (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) : ∀ n,
    Skel (LeafRel .v6ZkSingle) (· = ·) (friRunMO alg salts ch sched bits fuel s n)
      (friRunMO alg salts' ch sched bits fuel s n)
  | 0 => skel_pure rfl
  | n + 1 => (skel_friRunMO_salts ch sched bits fuel s n).bind_same fun rl =>
      (skel_friStepMO_salts alg salts salts' ch sched bits fuel n rl.1).bind_same fun _ =>
        skel_pure rfl

theorem skel_friOutMO_salts (params : FriParams) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    Skel (LeafRel .v6ZkSingle) (· = ·) (friOutMO params alg salts ch fuel claims s)
      (friOutMO params alg salts' ch fuel claims s) := by
  unfold friOutMO
  dsimp only
  refine (skel_refl (leafRel_refl _) _).bind_same fun _ => ?_
  refine (skel_friRunMO_salts alg salts salts' ch _ _ fuel _ _).bind_same fun _ => ?_
  exact skel_refl (leafRel_refl _) _

/-- **The challenge prefixes of the memoized prover on two salt tapes have the same skeleton**,
with equal results: in particular equal STARK challenges, schedule, folding challenges and query
indices. -/
theorem skel_chalPrefixMO_salts (pk : ProvingKey) (claims : Claims) (fuel : ℕ) :
    Skel (LeafRel .v6ZkSingle) (· = ·) (chalPrefixMO alg salts pk claims fuel)
      (chalPrefixMO alg salts' pk claims fuel) := by
  unfold chalPrefixMO
  exact (skel_starkRunMO_salts alg salts salts' pk claims).bind_same fun st =>
    (skel_friOutMO_salts alg salts salts' _ st.1.ch fuel _ st.1.state).bind_same fun _ =>
      skel_pure rfl

/-- **The stream runs of the challenge prefix on two salt tapes have equal results.** -/
theorem streamRun_chalPrefixMO_salts (pk : ProvingKey) (claims : Claims) (fuel : ℕ)
    (d0 : Digest) (ω : List Digest) (l₁ l₂ : Log ByteAns) :
    (Cryptix.CertiFRI.Oracle.streamRun d0 (chalPrefixMO alg salts pk claims fuel) ω l₁).1 =
      (Cryptix.CertiFRI.Oracle.streamRun d0 (chalPrefixMO alg salts' pk claims fuel) ω l₂).1 :=
  (skel_chalPrefixMO_salts alg salts salts' pk claims fuel).streamRun d0 ω l₁ l₂

end Salts

/-! ## The salt-free challenges of the stream run -/

section Phi

variable {nF H L B : ℕ}

/-- The challenge prefix of the stream run of `chalPrefixMO dummy` on the salt tapes `salts`, read
from the stream `ω`: its STARK part and its FRI part. -/
def streamPrefix (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (ω : Fin B → Digest) : StarkRun × FriRun :=
  ((Cryptix.CertiFRI.Oracle.streamRun default (chalPrefixMO dummy salts pk cl fuel) (List.ofFn ω)
      []).1.1.1,
    (Cryptix.CertiFRI.Oracle.streamRun default (chalPrefixMO dummy salts pk cl fuel) (List.ofFn ω)
      []).1.2.1)

/-- **The stream prefix does not depend on the salt tapes.** -/
theorem streamPrefix_salts_eq (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (salts salts' : HidingSalts) (cl : ByteZk.Claims) (ω : Fin B → Digest) :
    streamPrefix pk fuel dummy salts cl ω = streamPrefix pk fuel dummy salts' cl ω := by
  unfold streamPrefix
  rw [streamRun_chalPrefixMO_salts dummy salts salts' pk cl fuel default (List.ofFn ω) [] []]

/-- **The stream run's challenges are those of the salt-free stream prefix**, on the event that
the programmed run of the challenge prefix on the salt tapes `saltsOf σ` has fresh queries. -/
theorem streamChal_eq_streamPrefix (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (salts : HidingSalts) (cl : ByteZk.Claims) (σ : SaltRnd nF H L) (ω : Fin B → Digest)
    (hf : ProgFresh (chalPrefixMO dummy (saltsOf σ) pk cl fuel) [] (List.ofFn ω)) :
    streamChal pk fuel dummy cl σ ω = chalOfPair (streamPrefix pk fuel dummy salts cl ω) := by
  rw [← streamChal_eq_memo pk fuel dummy (cl, []) σ ω]
  dsimp only
  rw [runChalOf_progRun_proofMO, ← streamRun_eq_progRun _ _ _ hf,
    streamPrefix_salts_eq pk fuel dummy salts (saltsOf σ)]
  rfl

end Phi

end Cryptix.CertiFRI.Zk.WholeProof
