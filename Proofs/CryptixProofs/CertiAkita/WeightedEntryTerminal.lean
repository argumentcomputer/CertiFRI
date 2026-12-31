import CryptixProofs.CertiAkita.WeightedEntryFinal
import CryptixProofs.CertiAkita.WeightedTerminalPeel
import CryptixProofs.CertiAkita.WeightedQueryGlueTerminal

/-!
# The terminal seed from the recorded residual

Round 30 absorbs the hash of the 256 disclosed coefficients. Round
31 absorbs the proof-of-work digest. Its predecessor supplies the
residual state. The final-round witness separately verifies the PoW
digest and all forty opened leaves.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Execution

namespace Terminal

def fromFinal (source : Entry.FinalReader) : Seed := fun D s =>
  (dbAbsorbInfo D s).bind fun info =>
    if info.1 == 31 then
      (Entry.residual source D info.2.1).map fun r =>
        ⟨r.s3.wt3,polyTable 8 (polyOfArrayExt5 r.residual),r.s3.claim3⟩
    else none

theorem fromFinal_eq {D : Table} {st prev d : Digest64} {y : WhirQromY}
    {r : FinalResStateGen Inter.ctx} {source : Entry.FinalReader}
    (hA : dbAbsorbInfo D st = some (31,prev,digest64Bytes d,y))
    (hrFin : Entry.residual source D prev = some r) :
    fromFinal source D st =
      some ⟨r.s3.wt3,polyTable 8 (polyOfArrayExt5 r.residual),r.s3.claim3⟩ := by
  rw [fromFinal,hA,Option.bind_some]
  dsimp only
  rw [ite_eq_left (beq_self_eq_true _),hrFin,Option.map_some]

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods}
  {s : InterSc3State 8} {source : Entry.FinalReader}

theorem fromFinal_of_keys (k : Keys f) (nc : ¬DbHasCollision whirObs D)
    (h : source D f.rdFin.t1.state = some s) :
    fromFinal source D f.rdFin.t5.state =
      some ⟨s.wt3,polyTable 8 (polyOfArrayExt5 f.rdFin.residual),s.claim3⟩ := by
  have res : D (absorb1Key 30 f.rdFin.t1.state (k.kFin.yRes 0)) = some k.kFin.yResAbs :=
    k.kFin.hResAbsDb
  have pow : D (absorb1Key 31 (k.kFin.yResAbs 0) (k.kFin.yPow 0)) = some k.kFin.yPowAbs :=
    k.kFin.hPowAbsDb
  unfold absorb1Key at res pow
  have coeffs : dbPreimageRes D 256 (k.kFin.yRes 0) = some f.rdFin.residual :=
    dbPreimageRes_of_noCol nc f.rdFin.hresSz k.kFin.hResDb
  have prev := Entry.residual_eq (dbAbsorbInfo_of_noCol nc res) h coeffs
  rw [k.kFin.hMetaOut.2.2.2.1]
  have out := fromFinal_eq (dbAbsorbInfo_of_noCol nc pow) prev
  exact out

theorem final_peel (k : Keys f) (nc : ¬DbHasCollision whirObs D)
    (lookup : source D f.rdFin.t1.state = some s)
    (claimEq : s.claim3 = f.rdFin.claimOut.toModel)
    (weightEq : s.wt3 = Query.terminalWeight f)
    (size : point.size = 22) (len : oods.size = 2) :
    s.claim3 = whirClaimSum s.wt3 (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) ∨
    Hit (fromFinal source) k.kTerm := by
  have prior := fromFinal_of_keys k nc lookup
  rw [claimEq] at prior ⊢
  refine peel (w := s.wt3) k nc prior ?_
  rw [weightEq]
  exact Query.terminal_weight_identity f size len

end Terminal

namespace Entry

def terminal (seed : Seed) := Terminal.fromFinal (beforeTerminal seed)

theorem terminal_eq (seed : Seed) {D : Table} {st prev d : Digest64}
    {y : WhirQromY} {r : FinalResStateGen Inter.ctx}
    (hA : dbAbsorbInfo D st = some (31,prev,digest64Bytes d,y))
    (hrFin : finalRes seed D prev = some r) :
    terminal seed D st =
      some ⟨r.s3.wt3,polyTable 8 (polyOfArrayExt5 r.residual),r.s3.claim3⟩ :=
  Terminal.fromFinal_eq hA hrFin

theorem terminal_of_keys (seed : Seed) {D : Table} {point targets : Array EF}
    {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
    {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
    {f : M22 D point targets em c t claim root ρ γ β ξ oods}
    {s : InterSc3State 8} (k : Keys f) (nc : ¬DbHasCollision whirObs D)
    (hs3 : beforeTerminal seed D f.rdFin.t1.state = some s) :
    terminal seed D f.rdFin.t5.state =
      some ⟨s.wt3,polyTable 8 (polyOfArrayExt5 f.rdFin.residual),s.claim3⟩ :=
  Terminal.fromFinal_of_keys k nc hs3

end Entry

end Cryptix.CertiAkita.BlindedHop.Weighted
