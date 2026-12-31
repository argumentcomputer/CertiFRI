import CryptixProofs.CertiAkita.V7TailFrame

/-!
# An actual terminal-query failure hits the 24-block test

The fixed-context counting bound is over a uniform 24-block row.
The hit statement uses the actual table even when the entire proof is
selected adaptively. Controlling the joint event still requires that
the recorded prefix determine this test before its counter stream.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open PcsStep (Run Frame)
open DrawPins (Rows Shard)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Oracle (FractionLE)

variable (u : Run) (com : Rows) (θ : ℝ)

/-- Neither the restored path contents nor the observed indices enter
the fixed-context test. The claim data, challenges and rows still do. -/
theorem replace (pf : Compiled.MultiProof Fp5Model Digest64 u.P.batches u.P.queries)
    (idx : Fin u.P.queries → ℕ) (q : u.P.queries ≤ 187) :
    TailSet.miss { u with pf,idx } com θ q = TailSet.miss u com θ q := rfl

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : WireHash.Table) (policy : Interpret) {W : Type} (read : W → Option Sponge.Attempt)

/-- Projection onto just the terminal test, retaining the actual
proof of work, original opening geometry and current commitment rows. -/
def event (count : sys.fri.numQueries = 187) (w : W) (T : World sys extra) :=
  ∃ a π, read w = some a ∧ a.batch.proofs[0]? = some π ∧
    let f := PcsStep.frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π
    let com := rows sys extra outside policy a T
    ∃ ok : f.Shape, f.Restored ok ∧
      let test := TailSet.miss (f.actual ok) com (Profile.schedule sys).physicalTheta count.le
      test (blocks f) ∧ FractionLE test allowance

theorem terminal (prepared : Profile.prepared sys b = true)
    (count : sys.fri.numQueries = 187) (w : W) (T : World sys extra)
    (hit : PcsPart.part sys extra b vk outside policy read .queries w T) :
    event sys extra vk outside policy read count w T := by
  obtain ⟨a,_,π,ha,ok,_,_,_,hp,shape,restored,_,_,e⟩ := hit
  let f := PcsStep.frame (Profile.capped sys) vk a (physical sys extra outside T) 0 π
  let com := rows sys extra outside policy a T
  have ad : (Profile.schedule sys).Admits f.params := ((Profile.prepared_iff ..).mp prepared).1
  have live : (last f).2.2.ok = true := live_at _ _ _ _ 0 π ok.2.2
  have bad : (f.actual shape).QueryMiss com (Profile.schedule sys).physicalTheta := e.2.2.2.2
  exact ⟨a,π,ha,hp,shape,restored,(query_iff restored ad.2.2.2.1 count live com _).mp bad,
    (TailSet.miss_rate (Profile.schedule sys).physical_range.1.le (TailSet.height shape)
      count.le).mono_right (by
        change (Profile.schedule sys).physicalTheta^sys.fri.numQueries / 2^28 ≤ allowance
        rw [count]
        exact (Profile.schedule sys).terminal_rate.trans Schedule.terminal_le)⟩

theorem probability [Fintype W] (prepared : Profile.prepared sys b = true)
    (count : sys.fri.numQueries = 187)
    (M : Qrom.Prover (WireHash.Right sys extra) WireHash.Reply W) (Q : ℕ) :
    Qrom.probability M Qrom.xor Q (PcsPart.part sys extra b vk outside policy read .queries) ≤
      Qrom.probability M Qrom.xor Q (event sys extra vk outside policy read count) :=
  OuterAir.Paired.Public.mono M Qrom.xor Q
    (terminal sys extra b vk outside policy read prepared count)

end Cryptix.CertiAkita.V7.Tail
