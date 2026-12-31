import Cryptix.CertiAkita.PairedWire

/-!
# Statement binding for the opt-in public AFQ2 family

The 64-byte claim and all 16 canonical commitment words precede every
query. A fresh BLAKE2b personalization separates this family from the
existing verifiers. Within the new hash input, the previous 16-byte
personalization continues to distinguish AIR and opening lanes.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Cryptix.CertiBlake2b

structure Statement where
  claim : Digest64
  cm : Commitment
  deriving DecidableEq

def scopeBytes (st : Statement) := st.claim.toBytes ++ Fp128.encode st.cm

theorem scope_size (st : Statement) : (scopeBytes st).size = 320 := by
  rw [scopeBytes,ByteArray.size_append,Digest64.toBytes_size,Fp128.encode_size]

theorem scope_injective {st st' : Statement} (eq : scopeBytes st = scopeBytes st') :
    st = st' := by
  unfold scopeBytes at eq
  have prefixEq := ByteArray.append_inj_left eq
    (by rw [Digest64.toBytes_size,Digest64.toBytes_size])
  rw [prefixEq,ByteArray.append_right_inj] at eq
  have a := Digest64.toBytes_injective prefixEq
  have b := Fp128.encode_injective _ _ eq
  cases st; cases st'
  congr

def freshDomain := "Ix-Akita-Q2-PU01".toUTF8

theorem domains :
    freshDomain.size = 16 ∧
    [freshDomain,Paired.personal,FirstFold.personal,Work.freshPersonal,
      OuterAir.personal,OuterGkr.V2.personal,commitDomain,Shallow.personal,
      OuterRound.personal].Nodup := by decide +kernel

def input (st : Statement) (oldPersonal oldInput : ByteArray) :=
  scopeBytes st ++ (oldPersonal ++ oldInput)

theorem input_injective {st st' : Statement} {p p' x x' : ByteArray}
    (size : p.size = 16) (size' : p'.size = 16) (eq : input st p x = input st' p' x') :
    st = st' ∧ p = p' ∧ x = x' := by
  unfold input at eq
  have first := ByteArray.append_inj_left eq (by rw [scope_size,scope_size])
  rw [first,ByteArray.append_right_inj] at eq
  have second := ByteArray.append_inj_left eq (size.trans size'.symm)
  rw [second,ByteArray.append_right_inj] at eq
  exact ⟨scope_injective first,second,eq⟩

def raw (st : Statement) : OuterAir.Oracle 9 := fun k =>
  hashWithPersonal freshDomain (input st (Work.domain k) k.input)

def fold (st : Statement) : Paired.Coins := fun k =>
  hashWithPersonal freshDomain (input st Paired.personal (Paired.input k))

end Cryptix.CertiAkita.OuterAir.Paired.Public
