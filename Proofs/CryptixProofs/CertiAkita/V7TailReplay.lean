import CryptixProofs.CertiAkita.V7TailRecord

/-!
# The exact history obligations for charging the terminal queries

A candidate history specifies a transcript round and a number of
parent reads. Agreement requires the actual final absorption state
and the entire pre-draw predicate, pointwise at all counter rows.
The result charges only the covered executions. A proof that all
accepted shapes have such a history is separate.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open PcsStep (Run Frame)
open DrawPins (Rows Shard)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open Chain (Row)
open WireHash (Right Reply Table)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript)
open PrefixPrice (physical rows Interpret)

variable {sys : System5} {extra n : ℕ} {r : UInt64} {W : Type}
    (D : History sys extra r n W) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret) (read : W → Option Sponge.Attempt)
    (count : sys.fri.numQueries = 187)

def address (f : Frame) :=
  let s := (last f).2.2
  let k := Words.key s f.arities f.π.openingProof.finalPoly f.π.openingProof.queryPowWitness
  (s.inner.round+1,WireHash.transcriptPart f.H k)

def History.matches (G : Side sys extra r) (F : Active sys extra) (w : W)
    (f : Frame) (com : Rows) (ok : f.Shape) (q : f.params.numQueries ≤ 187) :=
  let p := D.log G F w
  address f = (r,toP3Digest p.2) ∧
  D.decode G p.1 = TailSet.miss (f.actual ok) com (Profile.schedule sys).physicalTheta q

def History.covers (G : Side sys extra r) (F : Active sys extra) (w : W) :=
  let T := world sys extra r G F
  ∀ a π, read w = some a → a.batch.proofs[0]? = some π →
    let f := PcsStep.frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π
    ∀ ok : f.Shape, f.Restored ok →
      D.matches G F w f (rows sys extra outside policy a T) ok count.le

theorem History.record (G : Side sys extra r) (F : Active sys extra) (w : W)
    (covered : D.covers vk outside policy read count G F w)
    (hit : event sys extra vk outside policy read count w (world sys extra r G F)) :
    D.mark G F w := by
  let T := world sys extra r G F
  obtain ⟨a,π,ha,hp,ok,restored,hit,rare⟩ := hit
  let f := PcsStep.frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π
  obtain ⟨whereAt,test⟩ := covered a π ha hp ok restored
  have aligned : blocks f = take (fun i => F (.inr (((),(D.log G F w).2),i))) := by
    change Words.row (transcript sys extra r outside G F) (address f).1 (address f).2 = _
    change address f = _ at whereAt
    rw [whereAt]
    exact counter outside G F _
  unfold History.mark checked
  dsimp only
  rw [test,←aligned]
  exact ⟨rare,hit⟩

theorem History.queries [Fintype W] (prepared : Profile.prepared sys b = true)
    (covered : ∀ G F w, PcsPart.part sys extra b vk outside policy read .queries w
      (world sys extra r G F) → D.covers vk outside policy read count G F w)
    (M : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ) :
    Qrom.probability M Qrom.xor Q (PcsPart.part sys extra b vk outside policy read .queries) ≤
      Chain.price Q (n+1) allowance := by
  apply D.estimate _ _ M Q
  intro G F w h
  exact D.record vk outside policy read count G F w (covered G F w h)
    (terminal sys extra b vk outside policy read prepared count w _ h)

end Cryptix.CertiAkita.V7.Tail
