import CryptixProofs.CertiAkita.LinkGameReceipt
import Cryptix.CertiAkita.Fp128Codec

/-!
# Public state determined at the link header

The seed query fixes the nonce. The binding query carries the seed
and exactly the report and moment region. Its answer fixes the three
public draws. The round-dependent fields are erased, with the initial
state used as a placeholder in both digest fields.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkHeader

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open LinkDigest (Seed Bind)
open LinkWire (Transcript componentCount reportCount momentCount)

def truncate (t : Transcript) : Transcript :=
  {t with bodies := #[],point := #[],finalState := t.state0,session := t.state0}

def header (s : Seed) (b : Bind) : ByteArray :=
  Fp128.le 4 s.nonce.val ++ b.reports

theorem header_size (s : Seed) (b : Bind) : (header s b).size = LinkWire.roundsStart := by
  rw [header,ByteArray.size_append,Fp128.le_size,b.size]
  rfl

/-- Reconstruct the public prefix without inspecting any round body or
calling the oracle again. The caller selects the profile dimension. -/
def parse? (nv : ℕ) (s : Seed) (b : Bind) (d : Digest64)
    (coins : LinkGame.Fields := LinkGame.nativeFields) : Option Transcript := do
  let wire := header s b
  let seed := toP3Digest b.seed
  let state0 := toP3Digest d
  let gold ← (List.range componentCount).mapM (coins.gold seed)
  let reports ← (List.range reportCount).mapM (LinkWire.report? wire)
  let moments ← (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire)
  let r ← coins.draw state0 0
  let t ← coins.draw state0 1
  let w ← coins.draw state0 2
  return ⟨nv,s.nonce.val,reports.toArray,moments.toArray,seed,gold.toArray,state0,r,t,w,
    #[],#[],state0,state0⟩

theorem truncate_idem (t : Transcript) : truncate (truncate t) = truncate t := rfl

end Cryptix.CertiAkita.LinkHeader
