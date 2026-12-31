import Cryptix.CertiAkita.AirPublic

/-!
# A 14-variable public multiplication trace

Eight input pairs repeat across 512 rows. The verifier derives the public
range bus independently from the specified inputs. Every range cell in
one eight-row period has multiplicity 64. The setup uses the public
fp128_dense quickstart seed.
-/

namespace Cryptix.CertiAkita.OuterAir.Example

open Fp128 OuterGoldilocks Cryptix.CertiFRI.P3

def operands (i : Nat) : Nat × Nat :=
  match i % 8 with
  | 0 => (0,1)
  | 1 => (p-1,p-1)
  | 2 => (radix,radix)
  | 3 => (radix-1,radix-1)
  | 4 => (chunk+1,p-2)
  | 5 => (0x0123456789abcdef,0xd1b54a32d192ed03)
  | 6 => (0xfedcba9876543210,0x3141592653589793)
  | _ => (0xffffffff00000000,0x9e3779b97f4a7c15)

def record (i : Nat) : Row :=
  let pair := operands i
  witness (Goldilocks.ofNat pair.1) (Goldilocks.ofNat pair.2)

def rows : Vector Row 512 := Vector.ofFn fun i => record i.val

def publicBus : List OuterLogUp.Entry :=
  (List.range 8).flatMap fun i =>
    (record i).cells.map fun v => ⟨64,16,[Ext.embed v]⟩

def context : OuterGkr.Context :=
  ⟨⟨1,2,3,4,5,6,7,8⟩,Ext.u,1,publicBus⟩

/-- The public test vector's expected commitment. The benchmark
recomputes these words from the original 512 rows and common setup. -/
def commitment : Commitment :=
  #v[0x450f0a8d20de9a2aa830497e9d970f28, 0x3a96177f23c3c5a2d961c3172442a5c8,
     0xefe584791b7fa1f067832e9d0a829ec3, 0xb07809114922c1d12043c84ed3e43d8b,
     0xab85560db912f672f053c5ad315f9e1f, 0x5dbd30c2c237bd28ce2c8b0f859dd989,
     0xcc4d65252c7095e2c72151403d783a85, 0x12d4d0719712d1e6ab306b05ea8ce5a1,
     0x83c2412a2af64659af1db6aae4195a0a, 0x2295ffb728327aaa7d8e526b3053f49b,
     0x0c7df351c996756dce926a5350fbf255, 0x0307815edec278e6b5f47488363837b3,
     0x9e175015c828a70dbc67ea80ccf63604, 0x13ed43f7168e87185f23f0a7293a60ec,
     0xfd0d3cc01bac8217b713f18266e393ef, 0x2c650c6b751ece84897019a64bebed9b]

def verify (b : ByteArray) : Bool :=
  if b.size != Disclosure.frameSize then false
  else (Fp128.setup? seed).any fun s => Disclosure.verify s context commitment b

theorem accepts (b : ByteArray) (ok : verify b = true) :
    b.size = Disclosure.frameSize ∧ ∃ s r t, Fp128.setup? seed = some s ∧
      request? 9 context commitment (Disclosure.prefixBytes b) = some r ∧
      r.point.length = 14 ∧ Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
      padded t = true ∧ Fp128.commit s t = commitment ∧
      r.value = eval r.point (packed 9 (asTrace t)) := by
  unfold verify at ok
  split at ok
  · contradiction
  obtain ⟨s,hs,passed⟩ := Option.any_eq_true _ _ |>.mp ok
  obtain ⟨size,r,t,result⟩ := Disclosure.accepted passed
  exact ⟨size,s,r,t,hs,result⟩

end Cryptix.CertiAkita.OuterAir.Example
