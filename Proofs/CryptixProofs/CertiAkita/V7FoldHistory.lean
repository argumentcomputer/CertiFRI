import CryptixProofs.CertiAkita.V7FoldHistoryAgreement
import CryptixProofs.CertiAkita.V7FoldLaw

/-!
# The selected fold test is fixed by the recorded history

This is equality of the predicates on all field elements. The two
proofs may have different later commitments and the two tables may
supply different counter responses at the target digest.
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
namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

theorem fold_event (v : Witness sys extra b vk outside k G) (policy : Interpret)
    (hi : k.val < u.f.arities.length) (h : u.foldLog = v.foldLog) :
    FoldLaw.event (Profile.schedule sys) (u.f.actual u.shape)
      (rows sys extra outside policy u.a u.full) k.val =
    FoldLaw.event (Profile.schedule sys) (v.f.actual v.shape)
      (rows sys extra outside policy v.a v.full) k.val := by
  have same := u.fold_same v h
  exact FoldLaw.congr rfl (u.layout_eq v same.common).1 same.opening (same.commit hi)
    same.tensor (u.rows_eq v policy same.common.pre)

end Witness
end Cryptix.CertiAkita.V7.Recovery
