import Cryptix.CertiAkita.DirectReduction
import CryptixProofs.CertiAkita.DirectOpeningCodec

/-!
# Direct transcript dimensions and range equations

Every draw is constrained by the canonical work predicate. The terminal
equations consume all five supplied values and the second stage starts
at precisely the first stage's result.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Reduction

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)


open QuadField (F E)
open QuadProduct (encodeRow)

theorem shape (a : Profile) :
    (dimension a = 25 ∧ axes a = 27 ∧ headerBytes a = 364 ∧ sumBytes a = 10128 ∧
      productBytes a = 1872 ∧ proofBytes a = 12620 ∧
      4*36864*a.width+73728 = 75571200) ∨
    (dimension a = 26 ∧ axes a = 28 ∧ headerBytes a = 368 ∧ sumBytes a = 10520 ∧
      productBytes a = 1940 ∧ proofBytes a = 13084 ∧
      4*36864*a.width+73728 = 151068672) := by
  cases a <;> decide +kernel

theorem successor_grid (a : Profile) :
    4*36864*a.width+73728 ≤ 2^axes a ∧
    (a.width/4)*1024*1024 = 2^axes a ∧
    32*4*(a.width/4)*256 ≤ a.capacity := by
  cases a <;> decide +kernel

theorem draw_exact {tag : String} {xs : List ByteArray} {nonce : ByteArray} {x : E}
    (ok : draw? tag xs nonce = some x) :
    let w := Qrom.unpack (hashWithPersonal tag.toUTF8 (framed (xs ++ [nonce])))
    nonce.size = 4 ∧ w.1.val = x.re.val ∧ w.2.1.val = x.im.val ∧ w.2.2.1.val < 2^104 := by
  obtain ⟨_,pass,hit⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at pass
  split at pass
  · next h => exact ⟨h,(QuadDraw.draw_iff ..).mp hit⟩
  · cases pass

theorem header_exact {x : Input} {cm : Image} {q : OpeningRequestV1} {op raw : ByteArray}
    {h : Header} (ok : header? x cm q op raw = some h) :
    Valid x cm q ∧ h.x = x ∧ h.cm = cm ∧ h.q = q ∧
    op = encodeRow h.opening ∧ h.bytes = raw ∧ raw.size = headerBytes x.profile := by
  obtain ⟨_,shapeOk,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,opening,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,matchOk,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at shapeOk matchOk
  split at shapeOk
  · next a =>
    split at matchOk
    · next b => exact ⟨a.1,rfl,rfl,rfl,(image_iff ..).mp opening,b,a.2⟩
    · cases matchOk
  · cases shapeOk

theorem point_length {h : Header} {n : Nat} {xs ys : List E}
    (ok : rangePoint h n xs = some ys) : ys.length = xs.length+n := by
  induction n generalizing xs with
  | zero =>
    rw [rangePoint] at ok
    cases ok
    rfl
  | succ k ih =>
    rw [rangePoint] at ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih rest,List.length_append,List.length_cons,List.length_nil]
    omega

theorem rounds_length {h : Header} {raw : ByteArray} {s : Stage} {b : E}
    {n off : Nat} {start stop : Cursor} (ok : sumRounds h raw s b n off start = some stop) :
    stop.point.length = start.point.length+n := by
  induction n generalizing start off with
  | zero =>
    rw [sumRounds] at ok
    cases ok
    rfl
  | succ k ih =>
    rw [sumRounds] at ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    have result := ih rest
    simp only [List.length_append,List.length_cons,List.length_nil] at result
    omega

def StageEquation (h : Header) (raw : ByteArray) (off : Nat) (s : Stage) (out : Claims) :=
  out.point.length = dimension h.x.profile ∧
  ∃ b c, sumDraw h raw off s 0 ⟨[],0⟩ [] = some b ∧
    sumRounds h raw s b (dimension h.x.profile) (off+4) ⟨[],mix b s.initial⟩ = some c ∧
    values? raw (off+4+dimension h.x.profile*stride s.phase) = some out.values ∧
    c.point = out.point ∧ c.claim = weight s.target out.point * mix b (applyGate s.phase out.values)

theorem stage_exact {h : Header} {raw : ByteArray} {off : Nat} {s : Stage} {out : Claims}
    (ok : stage? h raw off s = some out) : StageEquation h raw off s out := by
  obtain ⟨b,draw,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,rounds,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,values,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,check,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at check
  split at check
  · next eq =>
    have len := rounds_length rounds
    exact ⟨len.trans (Nat.zero_add _),b,c,draw,rounds,values,rfl,eq⟩
  · cases check

def RangeEquations (h : Header) (raw : ByteArray) (out : Claims) :=
  let n := dimension h.x.profile
  raw.size = sumBytes h.x.profile ∧
  ∃ tau first, rangePoint h n [] = some tau ∧ tau.length = n ∧
    StageEquation h raw 0 ⟨.range,tau,fun _ => 0⟩ first ∧
    StageEquation h raw (span .range n) ⟨.square,first.point,first.values⟩ out

theorem range_exact {h : Header} {raw : ByteArray} {out : Claims}
    (ok : reduce? h raw = some out) : RangeEquations h raw out := by
  obtain ⟨_,fit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tau,draw,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨first,range,square⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at fit
  split at fit
  · next size =>
    exact ⟨size,tau,first,draw,(point_length draw).trans (Nat.zero_add _),
      stage_exact range,stage_exact square⟩
  · cases fit

end Cryptix.CertiAkita.Direct.Reduction
