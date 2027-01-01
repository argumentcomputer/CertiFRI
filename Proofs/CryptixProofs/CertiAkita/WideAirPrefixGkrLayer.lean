import CryptixProofs.CertiAkita.WideAirPrefixGkrLoops

/-!
# One transparent GKR gate and its children

The complete ordered child vector is observed before either fold
challenge. The same vector is used in the gate equation and both
output claims. A successful layer continues the loop.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Ext5Air (gate4Ary foldQuad)

namespace Gkr

def factor (sp : GkrLayerSpec) (s : State) (t : Round) :=
  if sp.bitDepth == 0 then some GoldilocksExt5.one else eqEval s.2.2.1 t.2.2.2

def binaryGate (q : Block) (lam : E) :=
  gate2Ary q.2[0]! q.2[1]! q.2[2]! q.2[3]! lam

def quadGate (q : Block) (lam : E) :=
  gate4Ary q.2[0]! q.2[1]! q.2[2]! q.2[3]! q.2[4]! q.2[5]! q.2[6]! q.2[7]! lam

def binaryNext (t : Round) (q : Block) (ch : V7Challenger) (b : E) : State :=
  (q.1,ch,#[b] ++ t.2.2.2,foldPair b q.2[0]! q.2[1]!,foldPair b q.2[2]! q.2[3]!)

def quadNext (t : Round) (q : Block) (ch : V7Challenger) (a b : E) : State :=
  (q.1,ch,#[a,b] ++ t.2.2.2,foldQuad q.2[0]! q.2[1]! q.2[2]! q.2[3]! a b,
    foldQuad q.2[4]! q.2[5]! q.2[6]! q.2[7]! a b)

def binary (H : WhirHashOracle) (t : Round) (lam eqV : E) : Option (ForInStep State) := do
  let q ← read 4 t.1
  if eqV.mul (binaryGate q lam) != t.2.2.1 then failure
  let b ← sampleChallengeExt5With H (observeExt5SliceWith H t.2.1 q.2)
  pure (.yield (binaryNext t q b.1 b.2))

def quad (H : WhirHashOracle) (t : Round) (lam eqV : E) : Option (ForInStep State) := do
  let q ← read 8 t.1
  if eqV.mul (quadGate q lam) != t.2.2.1 then failure
  let a ← sampleChallengeExt5With H (observeExt5SliceWith H t.2.1 q.2)
  let b ← sampleChallengeExt5With H a.1
  pure (.yield (quadNext t q b.1 a.2 b.2))

def layer (H : WhirHashOracle) (sp : GkrLayerSpec) (s : State) : Option (ForInStep State) := do
  let l ← sampleChallengeExt5With H s.2.1
  let t ← sumcheck H sp s l.1 l.2
  let eqV ← if sp.bitDepth == 0 then some GoldilocksExt5.one else eqEval s.2.2.1 t.2.2.2
  if sp.arity == 1 then binary H t l.2 eqV else quad H t l.2 eqV

def Binary (H : WhirHashOracle) (t : Round) (lam eqV : E) (out : State) :=
  ∃ (q : Block) (ch : V7Challenger) (b : E),
    Reads 4 (t.1,Array.mkEmpty 4) q ∧ q.2.size = 4 ∧
    eqV.mul (binaryGate q lam) = t.2.2.1 ∧
    sampleChallengeExt5With H (observeExt5SliceWith H t.2.1 q.2) = some (ch,b) ∧
    out = binaryNext t q ch b

def Quad (H : WhirHashOracle) (t : Round) (lam eqV : E) (out : State) :=
  ∃ (q : Block) (ch₁ ch₂ : V7Challenger) (a b : E),
    Reads 8 (t.1,Array.mkEmpty 8) q ∧ q.2.size = 8 ∧
    eqV.mul (quadGate q lam) = t.2.2.1 ∧
    sampleChallengeExt5With H (observeExt5SliceWith H t.2.1 q.2) = some (ch₁,a) ∧
    sampleChallengeExt5With H ch₁ = some (ch₂,b) ∧
    out = quadNext t q ch₂ a b

def Layer (H : WhirHashOracle) (sp : GkrLayerSpec) (s out : State) :=
  ∃ (ch : V7Challenger) (lam : E) (t : Round) (eqV : E),
    sampleChallengeExt5With H s.2.1 = some (ch,lam) ∧
    Rounds H sp.deg sp.bitDepth (start sp s ch lam) t ∧ t.2.2.2.size = sp.bitDepth ∧
    factor sp s t = some eqV ∧
    ((sp.arity = 1 ∧ Binary H t lam eqV out) ∨ (sp.arity ≠ 1 ∧ Quad H t lam eqV out))

private theorem passed {A : Type} {x y : E} {k : PUnit → Option A} {out : A}
    (h : (if (x != y) = true then (failure >>= k) else k PUnit.unit) = some out) :
    x = y ∧ k PUnit.unit = some out := by
  by_cases eq : x = y
  · subst y
    simpa using h
  · rw [ite_eq_left (bne_iff_ne.mpr eq)] at h
    cases h

variable {H : WhirHashOracle} {lam eqV : E} {t : Round} {next : ForInStep State}

attribute [local irreducible] sampleChallengeExt5With read sumcheck binaryGate quadGate

theorem binary_checked (ok : binary H t lam eqV = some next) :
    ∃ out, next = .yield out ∧ Binary H t lam eqV out := by
  unfold binary at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨q,block,ok⟩
  rcases passed ok with ⟨eq,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ch,b⟩,draw,done⟩
  have trace := read_trace block
  have size : q.2.size = 4 := by simpa using trace.size
  exact ⟨binaryNext t q ch b,(Option.some.inj done).symm,q,ch,b,trace,size,eq,draw,rfl⟩

theorem quad_checked (ok : quad H t lam eqV = some next) :
    ∃ out, next = .yield out ∧ Quad H t lam eqV out := by
  unfold quad at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨q,block,ok⟩
  rcases passed ok with ⟨eq,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ch₁,a⟩,first,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ch₂,b⟩,second,done⟩
  have trace := read_trace block
  have size : q.2.size = 8 := by simpa using trace.size
  exact ⟨quadNext t q ch₂ a b,(Option.some.inj done).symm,
    q,ch₁,ch₂,a,b,trace,size,eq,first,second,rfl⟩

theorem layer_checked {s : State} {sp : GkrLayerSpec} (ok : layer H sp s = some next) :
    ∃ out, next = .yield out ∧ Layer H sp s out := by
  unfold layer at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ch,l⟩,draw,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨r,sc,ok⟩
  have branch : (factor sp s r >>= fun eq =>
      if sp.arity == 1 then binary H r l eq else quad H r l eq) = some next := by
    by_cases top : (sp.bitDepth == 0) = true
    · simp only [factor,ite_eq_left top]
      simpa only [ite_eq_left top] using ok
    · simp only [factor,ite_eq_right top]
      simpa only [ite_eq_right top] using ok
  rcases Option.bind_eq_some_iff.mp branch with ⟨eq,mix,ok⟩
  have rounds := sumcheck_trace sc
  have size : r.2.2.2.size = sp.bitDepth := by simpa [start] using rounds.size
  split at ok
  · rename_i arity
    obtain ⟨out,done,path⟩ := binary_checked ok
    exact ⟨out,done,ch,l,r,eq,draw,rounds,size,mix,.inl ⟨beq_iff_eq.mp arity,path⟩⟩
  · rename_i arity
    obtain ⟨out,done,path⟩ := quad_checked ok
    exact ⟨out,done,ch,l,r,eq,draw,rounds,size,mix,.inr ⟨fun h => arity (beq_iff_eq.mpr h),path⟩⟩

end Gkr
end Cryptix.CertiAkita.WideAirPrefix
