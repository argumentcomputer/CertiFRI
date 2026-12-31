import CryptixProofs.CertiAkita.WeightedRecorderLinkProgress
import CryptixProofs.CertiAkita.WeightedAlgebraRoundsReady

/-!
# Read the first three weighted sum-check tests from WHIR keys

Each test reconstructs the initial statement and previous coordinates
from stored absorption preimages. The current key supplies the two
coefficients. Its answer is used only after the test is determined.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Steps

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

structure Start where
  active : Instance
  rho : EF
  gamma : EF
  beta : EF
  xi : EF
  z₀ : EF
  z₁ : EF
  claim : EF

def Start.weight (b : Start) :=
  initialWeight b.active.x b.active.w b.beta.toModel b.xi.toModel b.z₀.toModel b.z₁.toModel

/-- The inverse is used only on the uniquely represented claim. -/
def seed (a : Second) (ξ : EF) : Start :=
  let s := a.active
  let scalar := s.ordinaryTarget a.rho.toModel a.gamma.toModel +
    a.beta.toModel * s.highTarget a.rho.toModel a.gamma.toModel +
    ξ.toModel * a.y₀.toModel + ξ.toModel ^ 2 * a.y₁.toModel
  ⟨s,a.rho,a.gamma,a.beta,ξ,a.z₀,a.z₁,Function.invFun GoldilocksExt5.toModel scalar⟩

def readStart (scope : Scope) (D : Table) (st : Digest64) : Option Start := do
  let (r,s,body,y) ← dbAbsorbInfo D st
  if r != 2 then failure
  let a ← readSecond scope D s body
  let (_,ξ) ← xofScanExt5 (wordsOf y) 0
  return seed a ξ

theorem scan_second {a : Second} {O : WhirHashOracle} {y : WhirQromY}
    {c t : V7Challenger} {ξ : EF}
    (hal : XofStreamAligned O (wordsOf y) (chFlushWith O c) 0)
    (hc : sampleChallengeExt5With O c = some (t,ξ)) (clean : ¬a.bad y) :
    ∃ n, xofScanExt5 (wordsOf y) 0 = some (n,ξ) := by
  unfold Second.bad Instance.badSecond at clean
  cases e : xofScanExt5 (wordsOf y) 0 with
  | none => rw [e] at clean; exact False.elim (clean trivial)
  | some out =>
    obtain ⟨n,x⟩ := out
    have eq := (sampleChallengeExt5With_eq_of_aligned_some hal e hc).1
    exact ⟨n,by rw [eq]⟩

theorem some_do {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl

theorem readStart_eq {scope : Scope} {D : Table} {s d e : Digest64} {y : WhirQromY}
    {a : Second} {n : ℕ} {ξ claim : EF} (nc : ¬DbHasCollision whirObs D)
    (key : D (absorb2Key 2 s d e) = some y)
    (read : readSecond scope D s (digest64PairBytes d e) = some a)
    (scan : xofScanExt5 (wordsOf y) 0 = some (n,ξ))
    (scalar : claim.toModel = a.active.ordinaryTarget a.rho.toModel a.gamma.toModel +
      a.beta.toModel * a.active.highTarget a.rho.toModel a.gamma.toModel +
      ξ.toModel * a.y₀.toModel + ξ.toModel ^ 2 * a.y₁.toModel) :
    readStart scope D (y 0) = some ⟨a.active,a.rho,a.gamma,a.beta,ξ,a.z₀,a.z₁,claim⟩ := by
  unfold absorb2Key at key
  rw [readStart,dbAbsorbInfo_of_noCol nc key,some_do]
  dsimp only
  rw [ite_eq_right (by decide : ¬ ((2:UInt64) != 2) = true),read,some_do,scan,some_do]
  unfold seed
  dsimp only
  rw [←scalar,Function.leftInverse_invFun goldilocksExt5_toModel_injective claim]
  rfl

def message (D : Table) (bytes : ByteArray) : Option (EF × EF) :=
  (decodeDigest64 bytes).bind (dbPreimageSc D)

def after (α a b : EF) : StepTarget → Option StepTarget
  | ⟨0,_,_,_,_⟩ => none
  | ⟨m+1,w,v,p,q⟩ => some ⟨m,w.update α,Updates.advance v p q α,a,b⟩

def readAux (scope : Scope) (D : Table) :
    ℕ → Digest64 → ByteArray → Option (Start × StepTarget)
  | 0, st, bytes => do
    let base ← readStart scope D st
    let (a,b) ← message D bytes
    return (base, Updates.step₀ base.weight base.claim a b)
  | j+1, st, bytes => do
    let (r,s,b,y) ← dbAbsorbInfo D st
    if r != (3+j).toUInt64 then failure
    let (base,t) ← readAux scope D j s b
    let (_,α) ← xofScanExt5 (wordsOf y) 0
    let (a,b) ← message D bytes
    let next ← after α a b t
    return (base,next)

def readStep (scope : Scope) (D : Table) (j : Fin 3) := readAux scope D j.val

def decodeKey (x : WhirQromX) : Option (Fin 3 × Digest64 × ByteArray) := do
  let (r,s,b) ← absorbKeyInfoOfOpt (some x)
  if h : 3 ≤ r.toNat ∧ r.toNat < 6 then some (⟨r.toNat - 3,by omega⟩,s,b) else none

def current (scope : Scope) (D : Table) (x : WhirQromX) : Option (Start × StepTarget) :=
  (decodeKey x).bind fun i => readStep scope D i.1 i.2.1 i.2.2

def marked (scope : Scope) (D : Table) (x : WhirQromX) (y : WhirQromY) :=
  ∃ b t, current scope D x = some (b,t) ∧
    t.bad (b.active.candidates b.rho.toModel b.gamma.toModel) y

def joint (scope : Scope) : Test := fun D x y => mark scope D x y ∨ marked scope D x y

theorem setup_clean {scope : Scope} {D : Table} (clean : ¬Trouble (joint scope) D) :
    ¬Hit scope D := by
  rintro ⟨x,y,key,bad⟩
  exact clean (.inr ⟨x,y,key,.inl bad⟩)

theorem no_collision {scope : Scope} {D : Table} (clean : ¬Trouble (joint scope) D) :
    ¬DbHasCollision whirObs D := fun h => clean (.inl h)

end Cryptix.CertiAkita.BlindedHop.Weighted.Steps
