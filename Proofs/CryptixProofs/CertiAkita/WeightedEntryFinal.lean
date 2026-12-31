import CryptixProofs.CertiAkita.WeightedEntry

/-!
# Round-30 residual lookup under the weighted initializer

The M22 residual has 256 coefficients. Its exact WHIR key, the
round-30 absorption and the final three-fold state all belong to
one database. The folded weight continues to come from the supplied
initializer.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Entry

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

abbrev FinalReader := Table → Digest64 → Option (InterSc3State 8)

def residual (prior : FinalReader) (D : Table) (s : Digest64) :
    Option (FinalResStateGen Inter.ctx) :=
  (dbAbsorbInfo D s).bind fun info =>
    if info.1 == 30 then
      (decodeDigest64 info.2.2.1).bind fun d =>
        (prior D info.2.1).bind fun u =>
          (dbPreimageRes D 256 d).map fun coeffs => ⟨u,coeffs⟩
    else none

def finalRes (seed : Seed) := residual (beforeTerminal seed)

variable {D : Table} {s prev d : Digest64} {y : WhirQromY}
  {u : InterSc3State 8} {coeffs : Array EF}

theorem residual_eq {prior : FinalReader}
    (key : dbAbsorbInfo D s = some (30,prev,digest64Bytes d,y))
    (h : prior D prev = some u) (values : dbPreimageRes D 256 d = some coeffs) :
    residual prior D s = some ⟨u,coeffs⟩ := by
  rw [residual,key,Option.bind_some]
  dsimp only
  rw [ite_eq_left (beq_self_eq_true _),decodeDigest64_digest64Bytes,Option.bind_some,
    h,Option.bind_some,values,Option.map_some]

theorem finalRes_eq (seed : Seed)
    (key : dbAbsorbInfo D s = some (30,prev,digest64Bytes d,y))
    (h : beforeTerminal seed D prev = some u) (values : dbPreimageRes D 256 d = some coeffs) :
    finalRes seed D s = some ⟨u,coeffs⟩ :=
  residual_eq key h values

end Cryptix.CertiAkita.BlindedHop.Weighted.Entry
