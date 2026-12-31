import CryptixProofs.CertiAkita.V7RecordScan
import CryptixProofs.CertiAkita.V7RecordUnique
import CryptixProofs.CertiAkita.V7RecoverPrice

/-!
# From a reached one-shard opening to a witnessed log

All world-dependent checks are taken from the original measured
attempt. The public conditions give the domain, schedule, decoded
system and the proof of one-shard coverage.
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
structure Conditions (sys : System5) (extra : ℕ) (b : BatchBounds) : Prop where
  one : b.shards = 1
  prepared : Profile.prepared sys b = true
  fixed : FixedKey.check (Profile.capped sys) b = true
  room : cap sys b ≤ span sys extra


variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}

def Conditions.witness (c : Conditions sys extra b) {F : Active sys extra}
    {a : Sponge.Attempt} {hdr : Header} {π : Shard}
    (ok : PrefixPrice.accepted sys extra b vk outside a (world sys extra (target k) G F))
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π) :
    Witness sys extra b vk outside k G :=
  ⟨F,a,hdr,π,⟨PrefixChain.ready sys extra b vk outside a c.one ok.1 c.fixed
    (max_le_iff.mp c.room).1 ok.2.2 ok.2.1,hh,hp,
      ((DrawPins.sampled_checks ok.2.1).2.2.1 0 hdr π hh hp).1⟩,
    ok.2.1,c.fixed,c.prepared,c.room⟩

namespace Witness

open Oracle (FractionLE Balanced)

variable (u : Witness sys extra b vk outside k G) (policy : Interpret)

def com := rows sys extra outside policy u.a u.full

def finalTest (v : Row 40) :=
  (view u.f).test (u.com policy) (Profile.schedule sys).physicalTheta (Tail.take v)

theorem final_price (count : sys.fri.numQueries = 187) :
    FractionLE (u.finalTest policy) Schedule.terminalRate := by
  have h : FractionLE (TailSet.miss (u.f.actual u.shape) (u.com policy)
      (Profile.schedule sys).physicalTheta count.le) Schedule.terminalRate := by
    refine (TailSet.miss_rate (Profile.schedule sys).physical_range.1.le
      (TailSet.height u.shape) count.le).mono_right ?_
    change (Profile.schedule sys).physicalTheta^sys.fri.numQueries / 2^28 ≤ _
    rw [count]
    exact (Profile.schedule sys).terminal_rate
  unfold finalTest
  rw [test_eq u.f u.shape count.le]
  exact h.comap (Balanced.precomp_injective
    (Fin.castLE_injective (by decide : 23+1 ≤ 40+1)))

theorem final_hit (count : sys.fri.numQueries = 187) (endU : u.AtEnd)
    (located : PcsPart.located u.f (u.com policy) (Profile.schedule sys).physicalTheta .queries) :
    u.finalTest policy (fun i => u.F (.inr (((),u.F (.inl u.endKey)),i))) := by
  obtain ⟨shape,restored,_,_,e⟩ := located
  have live : (Tail.last u.f).2.2.ok = true :=
    LookupDraw.live u.safe (u.final_phase endU).reached
  unfold finalTest
  rw [test_eq u.f shape count.le,←u.blocks endU]
  exact (Tail.query_iff restored u.admits.2.2.2.1 count live _ _).mp e.2.2.2.2

theorem final_unique (v : Witness sys extra b vk outside k G)
    (eu : u.AtEnd) (ev : v.AtEnd) (h : u.log = v.log) :
    u.finalTest policy = v.finalTest policy :=
  funext fun x => congrFun ((u.same v h).test eu ev policy _) (Tail.take x)

end Witness
end Cryptix.CertiAkita.V7.Recovery
