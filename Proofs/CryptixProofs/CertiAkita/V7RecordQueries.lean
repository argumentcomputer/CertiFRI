import CryptixProofs.CertiAkita.V7RecordSample

/-!
# Terminal-query soundness on a single physical oracle

For each measured depth, a recorded history determines one test
on all 24 digest blocks. This includes the test of the work answer.
Summing the 33 branch bounds permits the prover to choose the depth
adaptively and retains the original number of scalar queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
open Oracle (FractionLE)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret)
    {W : Type} (read : W → Option Sponge.Attempt)

def terminal (k : Fin 33) (w : W) (T : World sys extra) :=
  ∃ a hdr π, read w = some a ∧ PrefixPrice.accepted sys extra b vk outside a T ∧
    a.batch.preamble.headers[0]? = some hdr ∧ a.batch.proofs[0]? = some π ∧
    (arities sys hdr).length = k.val ∧
    PcsPart.located (frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π)
      (rows sys extra outside policy a T) (Profile.schedule sys).physicalTheta .queries

def queryProgram (k : Fin 33) : Program sys extra (7+k.val) 40 (embed sys extra (target k)) where
  start := seed sys extra (target k)
  path := fun G x => steps sys extra vk outside k G x.1 x.2.1 x.2.2
  copied := fun G x => copies sys extra vk outside k G x.1 x.2.1 x.2.2
  size := fun G x => steps_length sys extra vk outside k G x.1 x.2.1 x.2.2
  mark G ms r := ∃ u : Witness sys extra b vk outside k G,
    (u.AtEnd ∧ u.log = ms) ∧ u.finalTest policy r

variable (c : Conditions sys extra b) (count : sys.fri.numQueries = 187)

include count in
theorem query_rare (k : Fin 33) (G : Side sys extra (target k)) (ms : List (Parent sys extra)) :
    FractionLE ((queryProgram sys extra b vk outside policy k).mark G ms) Schedule.terminalRate := by
  exact unique_cost (fun u : Witness sys extra b vk outside k G => u.AtEnd ∧ u.log = ms)
    (fun u => u.finalTest policy) (by unfold Schedule.terminalRate;positivity)
    (fun u _ => u.final_price policy count)
    (fun u v a d => u.final_unique policy v a.1 d.1 (a.2.trans d.2.symm))

attribute [local irreducible] Chain.book WireHash.execute Qrom.probability

include c count in
theorem query_branch (k : Fin 33) [Fintype W] (M : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability M Qrom.xor Q (terminal sys extra b vk outside policy read k) ≤
      Chain.price Q (7+k.val+1) Schedule.terminalRate := by
  apply (queryProgram sys extra b vk outside policy k).bound read
    (by unfold Schedule.terminalRate;positivity)
    (query_rare sys extra b vk outside policy count k) _ _ M Q
  rintro G F w ⟨a,hdr,π,ha,ok,hh,hp,depth,located⟩
  let u := c.witness (outside := outside) (k := k) (G := G) (F := F) (vk := vk) ok hh hp
  have e : u.AtEnd := depth
  refine ⟨(a,hdr,π),selected_eq ha hh hp,?_⟩
  have hb := u.recorded
  change Chain.book F (steps sys extra vk outside k G a hdr π) [] (G (seed sys extra _)) =
    (u.log,F (.inl u.endKey)) at hb
  dsimp only [queryProgram]
  rw [hb]
  exact ⟨u,⟨e,rfl⟩,u.final_hit policy count e located⟩

include c in
theorem partition (w : W) (T : World sys extra)
    (hit : PcsPart.part sys extra b vk outside policy read .queries w T) :
    ∃ k : Fin 33, terminal sys extra b vk outside policy read k w T := by
  obtain ⟨a,hdr,π,ha,ok,_,_,hh,hp,located⟩ := hit
  have len := (RecoverLayout.bounds c.fixed ok.2.1 hh hp).rounds
  have eq := (RecoverLayout.recover (FixedKey.facts _ _ c.fixed).fixed ok.2.1 hh hp).arities_eq
  rw [eq] at len
  exact ⟨⟨_,Nat.lt_succ_of_le len⟩,a,hdr,π,ha,ok,hh,hp,rfl,located⟩

include c count in
theorem queries {Q N : ℕ} (cost : Q+101 ≤ N) (upper : N ≤ 2^64) :
    PcsPart.Limit sys extra b vk outside policy Q .queries (13/256 * WireHash.share N) := by
  intro U _ attempt M
  exact RecoverPrice.total
    (fun k => query_branch sys extra b vk outside policy attempt c count k M Q)
    (partition sys extra b vk outside policy attempt c) cost upper

end Cryptix.CertiAkita.V7.Recovery
