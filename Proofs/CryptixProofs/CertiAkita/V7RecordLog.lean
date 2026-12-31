import CryptixProofs.CertiAkita.V7RecordSum
import CryptixProofs.CertiAkita.V7RowLogPart

/-!
# The recorded-row alternative on the very same isolated circuit

The selector fixes a finite set of Merkle calls given only the
physical Merkle function and preamble. A failure against the rows
decoded from it has either a digest collision inside that set or
a missing physical call on an accepted path. Both families use
the same set. Its coverage is a separate probability question.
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
open OuterAir.Paired.Public (Hash)
open RowLog (Selector InputOutside FriOutside interpret exposure)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (choose : Selector)
    {W : Type} (read : W → Option Sponge.Attempt)

def unrecorded (w : W) (T : World sys extra) :=
  exposure sys extra b vk outside choose read InputOutside w T ∨
    exposure sys extra b vk outside choose read FriOutside w T

theorem row_cases (w : W) (T : World sys extra)
    (bad : rowFault sys extra b vk outside (interpret choose) read w T) :
    unrecorded sys extra b vk outside choose read w T :=
  bad.imp (RowLog.input_part sys extra b vk outside choose read w T)
    (RowLog.fri_part sys extra b vk outside choose read w T)

variable [Fintype W] (Q : ℕ) (A : Qrom.Prover (WireHash.Domain sys extra) Reply W) (h : Hash)

def exposureScore :=
  Qrom.probability (WireHash.pureInner sys extra Q A h) Qrom.xor Q
    (unrecorded sys extra b vk outside choose (read ∘ Qrom.Local.output))

theorem row_price :
    rowScore sys extra b vk outside (interpret choose) read Q A h ≤
      exposureScore sys extra b vk outside choose read Q A h :=
  OuterAir.Paired.Public.mono (WireHash.pureInner sys extra Q A h) Qrom.xor Q
    (row_cases sys extra b vk outside choose (read ∘ Qrom.Local.output))

end Cryptix.CertiAkita.V7.Recovery
