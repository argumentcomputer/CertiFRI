import CryptixProofs.CertiAkita.V7RecordSample
import CryptixProofs.CertiAkita.V7FoldHistory

/-!
# An adaptive fold failure is charged at its own round

Only claims, tensor draws, and the word committed at the chosen level
are needed by the test. The chosen fold may vary with the output,
and the measured suffix and Merkle paths are unrestricted.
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
open Oracle (FractionLE Balanced)

namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)


variable (policy : Interpret)

def foldTest (r : Row 40) :=
  ∃ x, PrefixChain.field r = some x ∧ FoldLaw.event (Profile.schedule sys) (u.f.actual u.shape)
    (u.com policy) k.val x

theorem fold_rate (hi : k.val < u.f.arities.length) :
    FractionLE (u.foldTest policy) (RecoverPrice.foldRate (Profile.schedule sys)) := by
  have g := TensorLaw.sampled_geometry u.prepared u.fixed u.yes u.load.head u.load.proof u.shape
  have bound := FoldLaw.rate (com := u.com policy) (i := k.val) g hi
  exact (OpeningDraw.rate41 bound).comap (Balanced.of_equiv Qrom.ResponseEquiv.digest).postcomp

theorem fold_unique (v : Witness sys extra b vk outside k G)
    (hi : k.val < u.f.arities.length) (h : u.foldLog = v.foldLog) :
    u.foldTest policy = v.foldTest policy := by
  unfold foldTest com
  rw [u.fold_event v policy hi h]

end Witness

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret)
    {W : Type} (read : W → Option Sponge.Attempt)

def foldBranch (i : Fin 32) (w : W) (T : World sys extra) :=
  ∃ a hdr π, read w = some a ∧ PrefixPrice.accepted sys extra b vk outside a T ∧
    a.batch.preamble.headers[0]? = some hdr ∧ a.batch.proofs[0]? = some π ∧
    let f := frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π
    ∃ ok : f.Shape, i.val < f.arities.length ∧
      FoldLaw.event (Profile.schedule sys) (f.actual ok) (rows sys extra outside policy a T)
        i.val ((f.actual ok).β i.val)

def foldProgram (k : Fin 33) : Program sys extra (7+k.val) 40 (embed sys extra (target k)) where
  start := seed sys extra (target k)
  path := fun G x => foldSteps sys extra vk outside k G x.1 x.2.2
  copied := fun G x => foldCopies sys extra vk outside k G x.1 x.2.2
  size := fun G x => foldSteps_length sys extra vk outside k G x.1 x.2.2
  mark G ms r := ∃ u : Witness sys extra b vk outside k G,
    (k.val < u.f.arities.length ∧ u.foldLog = ms) ∧ u.foldTest policy r

theorem fold_rare (k : Fin 33) (G : Side sys extra (target k)) (ms : List (Parent sys extra)) :
    FractionLE ((foldProgram sys extra b vk outside policy k).mark G ms)
      (RecoverPrice.foldRate (Profile.schedule sys)) :=
  unique_cost (fun u : Witness sys extra b vk outside k G =>
      k.val < u.f.arities.length ∧ u.foldLog = ms)
    (fun u => u.foldTest policy) (RecoverPrice.fold_nonneg _)
    (fun u p => u.fold_rate policy p.1)
    (fun u v a d => u.fold_unique policy v a.1 (a.2.trans d.2.symm))

variable (c : Conditions sys extra b)
include c

theorem fold_branch (i : Fin 32) [Fintype W] (M : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability M Qrom.xor Q (foldBranch sys extra b vk outside policy read i) ≤
      Chain.price Q (7+i.val+1) (RecoverPrice.foldRate (Profile.schedule sys)) := by
  let k := i.castSucc
  apply (foldProgram sys extra b vk outside policy k).bound read
    (RecoverPrice.fold_nonneg _) (fold_rare sys extra b vk outside policy k) _ _ M Q
  rintro G F w ⟨a,hdr,π,ha,ok,hh,hp,shape,hi,bad⟩
  let u := c.witness (outside := outside) (k := k) (G := G) (F := F) (vk := vk) ok hh hp
  refine ⟨(a,hdr,π),selected_eq ha hh hp,?_⟩
  have hb := u.fold_recorded
  change Chain.book F (foldSteps sys extra vk outside k G a π) [] (G (seed sys extra _)) =
    (u.foldLog,F (.inl (u.entry k.val))) at hb
  dsimp only [foldProgram]
  rw [hb]
  exact ⟨u,⟨hi,rfl⟩,_,u.fold_field hi,bad⟩

theorem fold_cover (w : W) (T : World sys extra)
    (hit : PcsPart.part sys extra b vk outside policy read .fold w T) :
    ∃ i : Fin 32, foldBranch sys extra b vk outside policy read i w T := by
  obtain ⟨a,hdr,π,ha,ok,_,_,hh,hp,shape,_,_,_,e⟩ := hit
  obtain ⟨i,hi,bad⟩ := FoldLaw.occurs e.2.2.2
  have len := (RecoverLayout.bounds c.fixed ok.2.1 hh hp).rounds
  exact ⟨⟨i,hi.trans_le len⟩,a,hdr,π,ha,ok,hh,hp,shape,hi,bad⟩

theorem folds {Q N : ℕ} (cost : Q+101 ≤ N) (upper : N ≤ 2^64) :
    PcsPart.Limit sys extra b vk outside policy Q .fold (83/256 * WireHash.share N) := by
  intro U _ attempt M
  refine (RecoverPrice.union (M := M) (Q := Q)
    (fold_cover sys extra b vk outside policy attempt c)).trans ?_
  exact (Finset.sum_le_sum fun i _ => fold_branch sys extra b vk outside policy attempt c i M Q).trans
    (RecoverPrice.fold_price _ cost upper)

end Cryptix.CertiAkita.V7.Recovery
