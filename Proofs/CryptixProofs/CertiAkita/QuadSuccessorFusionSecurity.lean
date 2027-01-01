import CryptixProofs.CertiAkita.QuadSuccessorFusionView

/-!
# From both range stages and the fold equations to one opening

This theorem is about the typed product verifier. Its verdict uses
only the public instance, ticket and oracle. The one remaining
evaluation is a multilinear opening of the entire committed vector
at the product verifier's final point. The executable range verifier
still stops one step earlier.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space payload put put_size put_inj)
open Fp128 (le le_size)
open Qrom (Prover probability xor)
open RangeSum (PacketData)
open scoped Classical

open QuadRound (Wrong Target Cursor Hit beginAt step)
open OracleReplay (trace)
open RangeSum (Program)

def publicProblem (x : WideAir.Public) (p : Prior) (H : Hash) : Option (Instance × Header) := do
  let k ← (QuadFold.base p.packet.bundle.packet).key?
  let r ← p.packet.bundle.run x H
  let last ← RangeSum.reduce (RangeSum.oracle H) r p.packet.proof
  let s ← QuadSetup.derive? k.profile.capacity
  return (⟨s,k,r.issue,H,last⟩,r.header)

def directory (x : WideAir.Public) (ledger : Hash → Register) (H : Hash) : Directory :=
  fun p => (publicProblem x p H).map fun (i,h) =>
    ⟨i,ledger (RangeSum.hide (outside H)) h.profile h.row⟩

def Check (p : Ticket) (i : Instance) (H : Hash) : Prop :=
  ∃ α c, (play p ⟨i,#[]⟩).run H = some (α,c) ∧
    model c.value = i.publicEval (model α) c.point * model p.value

/-- Neither the initial scalar nor any of the queries of the verifier
reads the hidden vector. -/
theorem same_play (p : Ticket) (i : Instance) (u v : Array F) :
    play p ⟨i,u⟩ = play p ⟨i,v⟩ := rfl

structure Game (W : Type) where
  refs : References
  statement : WideAir.Public
  select : W → Ticket
  ledger : Hash → Register
  later : W → Hash → Prop

namespace Game

variable {W : Type} (g : Game W)

def range : RangeSum.Game W where
  refs := g.refs
  statement := g.statement
  bytes := fun w => (g.select w).prior.packet
  ledger := fun G => g.ledger (priorView G)
  later := fun w H => g.later w H ∧
    ∃ i h, publicProblem g.statement (g.select w).prior (priorView H) = some (i,h) ∧
      Check (g.select w) i H

def digits (H : Hash) (r : Request) := vector g.range.experiment.ledger H r

def publicInput (H : Hash) (r : Request) (k : Key) (s : Array F) (last : Claims) : Instance :=
  ⟨s,k,r.issue,priorView H,last⟩

structure Single (w : W) (H : Hash) (r : Request) (k : Key) (s : Array F) : Prop where
  size : (g.digits H r).size = length r.header.profile
  payload : commit s r.header.profile (g.digits H r) = r.header.row
  opening : ∀ last, RangeSum.reduce (RangeSum.oracle H) r (g.select w).prior.packet.proof =
    some last → ∀ α c, (play (g.select w) ⟨publicInput H r k s last,#[]⟩).run H = some (α,c) →
      eval ((publicInput H r k s last).column (g.digits H r)) c.point = model (g.select w).value

def Missing (w : W) (H : Hash) :=
  ∃ r k s, g.range.experiment.Issued w H r k ∧ Anchored g.refs s k r.issue H ∧
    ¬ g.Single w H r k s

theorem lookup {w : W} {H : Hash} {r : Request} {k : Key} {s : Array F} {last : Claims}
    (issued : g.range.experiment.Issued w H r k) (anchor : Anchored g.refs s k r.issue H)
    (reduced : RangeSum.reduce (RangeSum.oracle H) r (g.select w).prior.packet.proof = some last) :
    publicProblem g.statement (g.select w).prior (priorView H) =
      some (publicInput H r k s last,r.header) := by
  have key : (QuadFold.base (g.select w).prior.packet.bundle.packet).key? = some k := issued.2.2
  have prev : (g.select w).prior.packet.bundle.run g.statement H = some r := issued.2.1
  simp only [publicProblem,key,stable,prev,sum_stable,reduced,
    (QuadSetup.receipt_iff ..).mpr anchor.setup,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem profiles {w : W} {H : Hash} {r : Request} {k : Key}
    (issued : g.range.experiment.Issued w H r k) :
    r.header.profile = k.profile ∧ k.profile = (g.select w).prior.profile := by
  have yes : (g.select w).prior.packet.bundle.run g.statement H = some r := issued.2.1
  have parsed := ((request_iff ..).mp yes).1
  obtain ⟨_,eq,j,read,p⟩ := (parse_iff ..).mp parsed
  have same : r.header.profile = k.profile :=
    p.trans (congrArg QuadRoot.Key.profile (QuadRoot.key_unique read issued.2.2))
  refine ⟨same,?_⟩
  have sz := congrArg ByteArray.size eq
  rw [bytes_size,same,(g.select w).prior.head] at sz
  have unique {a b : Profile} (e : extra a = extra b) : a = b := by
    cases a <;> cases b
    · rfl
    · exact False.elim ((by decide +kernel : extra .nv30 ≠ extra .nv32) e)
    · exact False.elim ((by decide +kernel : extra .nv32 ≠ extra .nv30) e)
    · rfl
  exact unique sz

theorem cases {w : W} {H : Hash} (missing : g.range.Missing w H) :
    g.Missing w H ∨ FalsePass (directory g.statement g.ledger (priorView H)) (g.select w) H := by
  obtain ⟨r,k,s,issued,anchor,none⟩ := missing
  by_cases ok : g.Single w H r k s
  case neg => exact .inl ⟨r,k,s,issued,anchor,ok⟩
  right
  obtain ⟨⟨_,i,h,field,check⟩,last,yes⟩ := issued.1
  obtain ⟨r',hit,reduced⟩ := Option.bind_eq_some_iff.mp yes
  cases Option.some.inj (hit.symm.trans issued.2.1)
  have pre := g.lookup issued anchor reduced
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pre.symm.trans field))
  obtain ⟨same,profile⟩ := g.profiles issued
  let t : Trial := ⟨publicInput H r k s last,g.digits H r⟩
  refine ⟨t,?_,profile,?_,?_,?_⟩
  · simp only [directory,pre,Option.map_some,masked]
    rfl
  · change (g.digits H r).size ≤ 2^(Radix16.variables k.profile)
    rw [ok.size,same]
    exact (shape _).2.2.1.le
  · obtain ⟨α,c,run,eq⟩ := check
    exact ⟨α,c,run,eq,ok.opening last reduced α c run⟩
  · rintro ⟨equations,opening⟩
    refine none ⟨ok.size,ok.payload,restore equations,last,reduced,?_⟩
    rw [same]
    exact opening

variable [Fintype W] (C : Prover Space Digest64 W) (Q : ℕ)

/-- The three remaining terms are joint events. The middle one now
requires one opening under the new payload. -/
theorem reduction (cap : Q+36 ≤ 2^64) :
    probability C xor Q g.range.Wrong ≤
      probability C xor Q g.range.experiment.Unanchored + probability C xor Q g.Missing +
      probability C xor Q g.range.experiment.Disputed +
      (5/128 + 1/2^19 + 1/2^15 + 1/512) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  have orig := g.range.explicit_reduction C Q cap
  have hit := joint (directory g.statement g.ledger) g.select C Q
  have bound := Qrom.probability_split C xor Q g.range.Missing g.Missing
    (fun w H => FalsePass (directory g.statement g.ledger (priorView H)) (g.select w) H)
    (fun _ _ => g.cases)
  have cost := price_le Q
  rw [add_mul]
  linarith only [orig,bound,hit,cost]

end Game
end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
