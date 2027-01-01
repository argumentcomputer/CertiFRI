import CryptixProofs.CertiAkita.WideAirPrefixGkrLayer

/-!
# From AIR preparation to every checked GKR layer

The relation connects the public rational boundary and the supplied
nonzero denominator to the outgoing GKR state. Each transition uses
the exact ordered children and requires its own gate equation. These
checks alone do not prove that the terminal state opens actual row
polynomials.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Ext5Air (gate4Ary foldQuad)

namespace Gkr

inductive Run (H : WhirHashOracle) : List GkrLayerSpec → State → State → Prop where
  | nil (s) : Run H [] s s
  | cons {sp rest a b c} : Layer H sp a b → Run H rest b c → Run H (sp :: rest) a c

def boundary (H : WhirHashOracle) (pubRat : E) (c : TwoCursor)
    (ch : V7Challenger) (den : E) : State :=
  (c,observeTaggedWith H ch .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty den),
    #[],pubRat.mul den,den)

def Execution (H : WhirHashOracle) (bits : Nat) (pubRat : E) (cur : TwoCursor)
    (ch : V7Challenger) (out : State) :=
  ∃ c den, cur.readFrontExt5 = some (c,den) ∧ den ≠ GoldilocksExt5.zero ∧
    Run H (gkrLayerSchedule bits).toList (boundary H pubRat c ch den) out

variable {H : WhirHashOracle} {bits : Nat} {rat : E} {c : TwoCursor}
    {ch : V7Challenger} {s out : State}

theorem sequence {specs : List GkrLayerSpec}
    (ok : forIn (m := Option) specs s (layer H) = some out) :
    Run H specs s out := by
  induction specs generalizing s with
  | nil =>
    rw [List.forIn_nil] at ok
    obtain rfl := Option.some.inj ok
    exact .nil _
  | cons sp specs ih =>
    rw [List.forIn_cons] at ok
    rcases Option.bind_eq_some_iff.mp ok with ⟨next,go,rest⟩
    obtain ⟨t,rfl,hit⟩ := layer_checked go
    exact .cons hit (ih rest)

attribute [local irreducible] sampleChallengeExt5With observeTaggedWith recvSumcheckPolyWith
  observeExt5SliceWith TwoCursor.readFrontExt5 gate2Ary gate4Ary foldPair foldQuad

theorem accepted
    (ok : verifyGkrLogupTransparentWith H bits rat c ch = some out) :
    Execution H bits rat c ch out := by
  unfold verifyGkrLogupTransparentWith at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨c₁,d⟩,readDen,ok⟩
  by_cases zero : (d == GoldilocksExt5.zero) = true
  · simp [zero] at ok
  simp only [zero,Bool.false_eq_true,↓reduceIte] at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨c₂,ch₂,r,num,den⟩,checked,done⟩
  have eq : (c₂,ch₂,r,num,den) = out := Option.some.inj done
  refine ⟨c₁,d,readDen,fun h => zero (beq_iff_eq.mpr h),?_⟩
  rw [←eq]
  apply sequence
  rw [Array.forIn_toList]
  exact checked

/-- The alternate branch of the executable always has arity two
in bits and degree five at the production schedule. -/
theorem schedule (bits : Nat) :
    ∀ sp ∈ (gkrLayerSchedule bits).toList,
      (sp.arity = 1 ∧ sp.deg = 3) ∨ (sp.arity = 2 ∧ sp.deg = 5) := by
  let valid := fun sp : GkrLayerSpec =>
    (sp.arity = 1 ∧ sp.deg = 3) ∨ (sp.arity = 2 ∧ sp.deg = 5)
  have go : ∀ (k l : Nat) (acc : Array GkrLayerSpec), (∀ sp ∈ acc.toList, valid sp) →
      ∀ sp ∈ (gkrLayerSchedule4Ary k l acc).toList, valid sp := by
    intro k
    induction k with
    | zero => intro l acc ok; exact ok
    | succ k ih =>
      intro l acc ok
      rw [gkrLayerSchedule4Ary]
      apply ih
      intro sp mem
      rw [Array.toList_push,List.mem_append,List.mem_singleton] at mem
      rcases mem with left|rfl
      · exact ok _ left
      · exact .inr ⟨rfl,rfl⟩
  rw [gkrLayerSchedule]
  split
  · apply go
    simp [valid]
  · apply go
    simp

end Gkr

open WideAir (Public Shape Obligations prepareWith)

variable {H : WhirHashOracle} {x : Public} {ctx pcs air : ByteArray}
    {s : Shape} {root : Digest64} {α β : GoldilocksExt5}

def Layers (H : WhirHashOracle) (x : Public) (ctx air : ByteArray)
    (s : Shape) (root : Digest64) (α β : GoldilocksExt5) :=
  ∃ (c₀ c₁ : TwoCursor) (ch₂ ch₃ : V7Challenger) (rat : GoldilocksExt5) (out : Gkr.State),
    TwoCursor.init air = some (.transparent,c₀) ∧
    c₀.readFrontDigest64 = some (c₁,root) ∧
    sampleChallengeExt5With H ((initAirChallengerWith H s.params ctx).observeDigest64 root) =
      some (ch₂,α) ∧
    sampleChallengeExt5With H ch₂ = some (ch₃,β) ∧
    computeSignedPubRat α β (WideAir.entries x) = some rat ∧
    verifyGkrLogupTransparentWith H (s.logN + 2) rat c₁ ch₃ = some out ∧
    Gkr.Execution H (s.logN + 2) rat c₁ ch₃ out ∧ out.2.2.1.size = s.logN + 2

theorem Receipt.layers (h : Receipt H x ctx air s root α β) :
    Layers H x ctx air s root α β := by
  obtain ⟨c₀,c₁,ch₂,ch₃,rat,c₂,ch₄,r,num,den,init,read,first,second,pubEq,gkr,length⟩ := h.gkr
  exact ⟨c₀,c₁,ch₂,ch₃,rat,(c₂,ch₄,r,num,den),init,read,first,second,pubEq,gkr,
    Gkr.accepted gkr,length⟩

theorem prepared_layers {o : Obligations} (ok : prepareWith H x ctx pcs air = some o) :
    o.air.root0 = o.pcs.root ∧ ∃ α β,
      Receipt H x ctx air o.shape o.pcs.root α β ∧ Layers H x ctx air o.shape o.pcs.root α β := by
  obtain ⟨_,_,_,_,rootEq,_,_,α,β,h⟩ := prepared_full ok
  exact ⟨rootEq,α,β,h,h.layers⟩

end Cryptix.CertiAkita.WideAirPrefix
