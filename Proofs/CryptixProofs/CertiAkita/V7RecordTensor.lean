import CryptixProofs.CertiAkita.V7TensorHistory
import CryptixProofs.CertiAkita.V7TensorProjectionLocal

/-!
# Sixth-turn soundness for the physical tensor schedule

After fixing the side answers and a six-parent log, all compatible
accepted attempts induce one bad-challenge test. Its counting
estimate applies to the actual variable-stride sampler with all
1,280 counters reserved. No successful rejection run is conditioned on.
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
open PrefixChain (Parent)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)

open Oracle (FractionLE)

namespace Wide.Witness
variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
    {outside : Table} {G : Wide.Side sys extra} (u : Wide.Witness sys extra b vk outside G)
    (policy : Interpret)

def check := TensorProjection.test (Profile.schedule sys) u.f u.shape (u.com policy)

theorem rate : FractionLE (u.check policy) (RecoverPrice.tensorRate (Profile.schedule sys)) := by
  have g := TensorLaw.sampled_geometry u.conditions.prepared u.conditions.fixed
    u.yes u.hh u.hp u.shape
  exact TensorProjection.test_rate (f := u.f) (ok := u.shape) g

theorem same (v : Wide.Witness sys extra b vk outside G) (h : u.log = v.log) :
    u.check policy = v.check policy := by
  obtain ⟨shape,raw,com⟩ := u.unique v policy h
  exact TensorProjection.test_eq _ u.shape v.shape rfl shape raw com

theorem hit (loc : PcsPart.located u.f (u.com policy) (Profile.schedule sys).physicalTheta .tensor) :
    u.check policy (fun i => u.F (.inr (((),u.F (.inl u.x6)),i))) := by
  obtain ⟨_,_,bad,_,miss⟩ := loc
  have ph := u.at_five
  have safe := u.safe
  rw [←u.equalT] at ph safe
  rw [←u.row_eq]
  exact TensorProjection.test_hit (f := u.f) (ok := u.shape) (d := u.d5) ph safe
    u.layout.positive u.layout.tensorCap bad miss.2.2

end Wide.Witness

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret)
    {W : Type} (read : W → Option Sponge.Attempt)

def tensorProgram : Program sys extra 6 1279 (Wide.embed sys extra) where
  start := Wide.seed sys extra
  path := fun G x => Wide.steps sys extra vk outside G x.1 x.2.2
  copied := fun G x => Wide.copies sys extra vk outside G x.1 x.2.2
  size := fun G x => Wide.steps_length sys extra vk outside G x.1 x.2.2
  mark G ms r := ∃ u : Wide.Witness sys extra b vk outside G, u.log = ms ∧ u.check policy r

theorem tensor_rare (G : Wide.Side sys extra) (ms : List (Parent sys extra)) :
    FractionLE ((tensorProgram sys extra b vk outside policy).mark G ms)
      (RecoverPrice.tensorRate (Profile.schedule sys)) :=
  unique_cost (fun u : Wide.Witness sys extra b vk outside G => u.log = ms)
    (fun u => u.check policy) (RecoverPrice.tensor_nonneg _)
    (fun u _ => u.rate policy)
    (fun u v a d => u.same policy v (a.trans d.symm))

variable (c : Conditions sys extra b)
include c

theorem tensor_raw [Fintype W] (M : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability M Qrom.xor Q (PcsPart.part sys extra b vk outside policy read .tensor) ≤
      Chain.price Q 7 (RecoverPrice.tensorRate (Profile.schedule sys)) := by
  apply (tensorProgram sys extra b vk outside policy).bound read
    (RecoverPrice.tensor_nonneg _) (tensor_rare sys extra b vk outside policy) _ _ M Q
  rintro G F w ⟨a,hdr,π,ha,ok,_,_,hh,hp,bad⟩
  let u := Wide.witness (outside := outside) (G := G) (F := F) (vk := vk) c ok hh hp
  refine ⟨(a,hdr,π),selected_eq ha hh hp,?_⟩
  have hb := u.recorded
  change Chain.book F (Wide.steps sys extra vk outside G a π) [] (G (Wide.seed sys extra)) =
    (u.log,F (.inl u.x6)) at hb
  dsimp only [tensorProgram]
  rw [hb]
  exact ⟨u,rfl,u.hit policy bad⟩

theorem tensor {Q N : ℕ} (cost : Q+101 ≤ N) (upper : N ≤ 2^64) :
    PcsPart.Limit sys extra b vk outside policy Q .tensor (83/256 * WireHash.share N) :=
  fun _ _ attempt M => (tensor_raw sys extra b vk outside policy attempt c M Q).trans
    (RecoverPrice.tensor_price _ cost upper)

end Cryptix.CertiAkita.V7.Recovery
