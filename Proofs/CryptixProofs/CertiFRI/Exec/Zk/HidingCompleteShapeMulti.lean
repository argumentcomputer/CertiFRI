import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteChain
import CryptixProofs.CertiFRI.Exec.Stark.StateZk
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Nested

/-!
# Uniform widths and the multi-arity shape check of the honest single proof

The first two FRI checks of `FriRest` on the honest single proof:

* `widthsUniform_honest`: the opening claims of the honest run have as many values at every
  point of a matrix as at its first;
* `shapeOkMultiArity_honest`: the honest opening proof passes the multi-arity shape check for the
  shipped schedule.

The claims are those of `openingClaimsZk` on the shard proof without opening proof, which passes
`shapeOkZk` with the honest proof since `shapeOkZk` does not read the opening proof
(`shapeOkZk_shardWith`). Their shape is `hidingShape` (nonempty, every matrix opened at one or
two points); the sizes of the opening proof hold by construction of the prover.

The parameter conditions read only the key: at least one query, a positive arity cap, a final
polynomial shorter than every committed trace (`logFinalPolyLen ≤ d` for every log degree `d` of
`pubLogDegrees`), and a first domain inside the two-adic subgroup of Goldilocks. The engine
condition is that its final polynomials have `finalPolyLen` coefficients.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Exec.Stark (hidingShape zkTraceShapes zkFixedShapes shapeZkFacts_of_shapeOkZk
  claimShape_openingClaimsZk widthsUniform_openingClaimsZk hidingShape_flatten_ne_nil
  size_claimPointsZk size_claimValues_of_uniform)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)

/-! ## The hiding shape -/

/-- Every matrix of a hiding shape is opened at some point. -/
theorem numPoints_ne_of_mem_hidingShape {F D : Type} (sys : System F D) (d : ℕ)
    (hp : HidingParams) (active : Array Bool) (logDegrees : Array ℕ) :
    ∀ m ∈ (hidingShape sys d hp active logDegrees).flatten, m.numPoints ≠ 0 := by
  intro m hm
  rcases hc : sys.preprocessedCommit with _ | c <;>
  simp [hidingShape, zkTraceShapes, zkFixedShapes, hc] at hm
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl <;> simp
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl |
      ⟨_, _, _, h⟩
    all_goals try simp
    split at h <;> (simp only [Option.some.injEq] at h; subst h; simp)

/-- The shape check of a hiding proof does not read its opening proof. -/
theorem shapeOkZk_shardWith (hp : HidingParams) (pub : SinglePublic) (sr : StarkRun)
    (op : Opened) (fp fp' : FriProof Goldilocks Ext Digest Wire.HidingPaths Wire.HidingPaths) :
    shapeOkZk hp pub.sys (shardWith pub sr op fp) =
      shapeOkZk hp pub.sys (shardWith pub sr op fp') :=
  rfl

/-- The log degrees of the shape of claims are their log degrees. -/
theorem logDegree_mem_claimLogDegrees {EF D : Type} {cl : Array (CommitmentOpening EF D)}
    {m : MatrixShape} (hm : m ∈ (claimShape cl).flatten) :
    m.logDegree ∈ (claimLogDegrees cl).flatten := by
  have h : claimLogDegrees cl = (claimShape cl).map (List.map (·.logDegree)) := by
    simp [claimLogDegrees, claimShape, Function.comp_def]
  rw [h, ← List.map_flatten]
  exact List.mem_map_of_mem hm

/-! ## The shape check from its parts -/

section Parts

variable (G : DomainSep.KeyedInput → Digest)

/-- **The multi-arity shape check of an opening proof built as the honest prover builds it**: the
round openings are `roundOpening` of some matrices, the input openings are `inputOpening` of
batches of the dimensions of the shape, the commitments, witnesses and final polynomial have the
sizes the parameters give, under the parameter conditions of the check. -/
theorem shapeOkMultiArity_of_parts {cl : Array (CommitmentOpening Ext Digest)}
    {params : FriParams}
    {fp : FriProof Goldilocks Ext Digest Wire.HidingPaths Wire.HidingPaths}
    {bs : List (List (Matrix Goldilocks) × SaltTape)} {indices : Array ℕ} (salts : HidingSalts)
    (Ms : ℕ → Matrix Ext)
    (hq : params.numQueries ≠ 0) (ha : params.maxLogArity ≠ 0)
    (hne : (claimShape cl).flatten ≠ [])
    (hpts : ∀ m ∈ (claimShape cl).flatten, m.numPoints ≠ 0)
    (hfin : ∀ m ∈ (claimShape cl).flatten,
      params.logFinalHeight ≤ m.logDegree + params.logBlowup)
    (htwo : logMaxHeight params.logBlowup (claimShape cl) ≤ 32)
    (huni : widthsUniform cl = true)
    (hcom : fp.commitPhaseCommits.size = (scheduleOfShape params (claimShape cl)).length)
    (hwit : fp.commitPowWitnesses.size = (scheduleOfShape params (claimShape cl)).length)
    (hop : fp.commitPhaseOpenings =
      ((List.range (scheduleOfShape params (claimShape cl)).length).map fun i =>
        roundOpening G params.numQueries (scheduleOfShape params (claimShape cl)) salts indices
          (Ms i) i).toArray)
    (hfp : fp.finalPoly.size = params.finalPolyLen)
    (hin : fp.inputOpenings = (bs.map (inputOpening G params (claimShape cl) indices)).toArray)
    (hlen : (claimShape cl).length = bs.length)
    (hdims : ∀ b (hb : b < bs.length),
      batchDims params.logBlowup ((claimShape cl).getD b []) = dimsOf bs[b].1) :
    shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params (claimShape cl)) params
      (claimShape cl) (cl.map (·.commitment)) (claimPoints cl) (claimValues cl) fp = true := by
  have hsv := scheduleValid_scheduleOfShape (Nat.pos_of_ne_zero ha) hne hfin
  unfold shapeOkMultiArity
  simp only [Bool.and_eq_true, and_assoc, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq]
  refine ⟨hq, ha, ?_, ?_, htwo, hsv, ?_, size_claimPointsZk _ cl,
    size_claimValues_of_uniform _ cl huni, hcom, hwit, ?_, ?_, hfp, ?_, ?_⟩
  · simpa [List.isEmpty_iff] using hne
  · rw [List.all_eq_true]
    intro m hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨hpts m hm, hfin m hm⟩
  · simp [claimShape]
  · rw [hop]; simp
  · rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [hop, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨rfl, Array.size_ofFn⟩, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro x hx
    obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
    simp [siblingsAt]
  · rw [hin]; simp [hlen]
  · rw [List.all_eq_true]
    intro b hb
    rw [List.mem_range] at hb
    have hb' : b < bs.length := hlen ▸ hb
    have hsz := congrArg Array.size (hdims b hb')
    rw [batchDims, List.size_toArray, List.length_map, Merkle.size_dimsOf] at hsz
    rw [hin, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hb']
    simp only [Option.map_some, Bool.and_eq_true, beq_iff_eq]
    refine ⟨by simp [inputOpening, inputIdx], ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hx
    rw [Merkle.size_rowsAt, hsz]
    exact beq_self_eq_true _

end Parts

/-! ## The honest single proof -/

section Honest

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- The shard proof of the honest run without opening proof passes the shape check. -/
theorem shapeOkZk_honestEmpty {hp : HidingParams}
    (h : StarkShapeOk G pk a salts claims fuel hp) :
    shapeOkZk hp pk.pub.sys (shardWith pk.pub (starkRun G pk a salts claims)
      (a.opened (starkRun G pk a salts claims).ch) emptyFri) = true :=
  (shapeOkZk_shardWith hp pk.pub _ _ _ _).trans h.1

/-- **The opening claims of the honest run have uniform widths.** -/
theorem widthsUniform_honest {hp : HidingParams}
    (h : StarkShapeOk G pk a salts claims fuel hp) :
    widthsUniform (honestClaims G pk a salts claims) = true :=
  widthsUniform_openingClaimsZk _ (shapeOkZk_honestEmpty G pk a salts claims fuel h) _

/-- The claim shape of the honest run is the hiding shape of the key. -/
theorem claimShape_honest_hidingShape {hp : HidingParams}
    (h : StarkShapeOk G pk a salts claims fuel hp) :
    claimShape (honestClaims G pk a salts claims) =
      hidingShape pk.pub.sys (ExtensionOps.degree (F := Goldilocks) (EF := Ext)) hp
        pk.pub.active pk.pub.logDegrees :=
  claimShape_openingClaimsZk hp pk.pub.sys _ (shapeOkZk_honestEmpty G pk a salts claims fuel h) _

/-- **The honest opening proof passes the multi-arity shape check** for the shipped schedule,
when the key asks for at least one query, a positive arity cap, a final polynomial shorter than
every committed trace and a first domain in the two-adic subgroup, and the engine's final
polynomials have `finalPolyLen` coefficients. -/
theorem shapeOkMultiArity_honest {hp : HidingParams}
    (hshape : StarkShapeOk G pk a salts claims fuel hp)
    (hin : InputShapeOk G pk a salts claims fuel)
    (hq : pk.pub.sys.fri.numQueries ≠ 0) (ha : pk.pub.sys.fri.maxLogArity ≠ 0)
    (hfin : ∀ d ∈ (pubLogDegrees pk.pub).flatten, pk.pub.sys.fri.logFinalPolyLen ≤ d)
    (htwo : pubLogMaxHeight pk.pub ≤ 32)
    (hfp : ∀ ch sched betas, (a.finalPoly ch sched betas).size = pk.pub.sys.fri.finalPolyLen) :
    shapeOkMultiArity (F := Goldilocks) (honestArities G pk a salts claims) pk.pub.sys.fri
      (claimShape (honestClaims G pk a salts claims))
      ((honestClaims G pk a salts claims).map (·.commitment))
      (claimPoints (honestClaims G pk a salts claims))
      (claimValues (honestClaims G pk a salts claims))
      (hidingSingleProofOf G pk a salts claims fuel).openingProof = true := by
  have hz := shapeOkZk_honestEmpty G pk a salts claims fuel hshape
  have hsh := claimShape_honest_hidingShape G pk a salts claims fuel hshape
  have hact : activeIndices pk.pub.active ≠ [] := (shapeZkFacts_of_shapeOkZk hz).act_ne
  obtain ⟨i1, i2, -, -, -⟩ := hin
  refine shapeOkMultiArity_of_parts G (cl := honestClaims G pk a salts claims)
    (params := pk.pub.sys.fri) (bs := inputBatches pk a salts (starkRun G pk a salts claims).ch)
    (indices := (honestFri G pk a salts claims fuel).indices) salts
    (fun i => roundMatrix G a (starkRun G pk a salts claims).ch
      (honestFri G pk a salts claims fuel) pk.pub.sys.fri.commitPowBits fuel salts
      (honestSchedState G pk a salts claims) i)
    hq ha ?_ ?_ ?_ ?_ (widthsUniform_honest G pk a salts claims fuel hshape)
    (size_friRun_commits G a salts (starkRun G pk a salts claims).ch
      (honestFri G pk a salts claims fuel).sched pk.pub.sys.fri.commitPowBits fuel
      (honestSchedState G pk a salts claims) (honestArities G pk a salts claims).length)
    (size_friRun_witnesses G a salts (starkRun G pk a salts claims).ch
      (honestFri G pk a salts claims fuel).sched pk.pub.sys.fri.commitPowBits fuel
      (honestSchedState G pk a salts claims) (honestArities G pk a salts claims).length)
    rfl (hfp _ _ _) rfl i1 i2
  · rw [hsh]
    exact hidingShape_flatten_ne_nil _ _ _ hact _
  · rw [hsh]
    exact numPoints_ne_of_mem_hidingShape _ _ _ _ _
  · intro m hm
    have h1 := logDegree_mem_claimLogDegrees hm
    rw [claimLogDegrees_claimsOfRun] at h1
    have h2 := hfin _ h1
    unfold FriParams.logFinalHeight
    omega
  · rw [logMaxHeight_claimsOfRun]
    exact htwo

/-- **The first two FRI checks of `FriRest`**: uniform widths and the multi-arity shape check of
the honest proof. -/
theorem friRest_widths_shape {hp : HidingParams}
    (hshape : StarkShapeOk G pk a salts claims fuel hp)
    (hin : InputShapeOk G pk a salts claims fuel)
    (hq : pk.pub.sys.fri.numQueries ≠ 0) (ha : pk.pub.sys.fri.maxLogArity ≠ 0)
    (hfin : ∀ d ∈ (pubLogDegrees pk.pub).flatten, pk.pub.sys.fri.logFinalPolyLen ≤ d)
    (htwo : pubLogMaxHeight pk.pub ≤ 32)
    (hfp : ∀ ch sched betas, (a.finalPoly ch sched betas).size = pk.pub.sys.fri.finalPolyLen) :
    widthsUniform (honestClaims G pk a salts claims) = true ∧
      shapeOkMultiArity (F := Goldilocks) (honestArities G pk a salts claims) pk.pub.sys.fri
        (claimShape (honestClaims G pk a salts claims))
        ((honestClaims G pk a salts claims).map (·.commitment))
        (claimPoints (honestClaims G pk a salts claims))
        (claimValues (honestClaims G pk a salts claims))
        (hidingSingleProofOf G pk a salts claims fuel).openingProof = true :=
  ⟨widthsUniform_honest G pk a salts claims fuel hshape,
    shapeOkMultiArity_honest G pk a salts claims fuel hshape hin hq ha hfin htwo hfp⟩

end Honest

end Cryptix.CertiFRI.Zk.HidingComplete
