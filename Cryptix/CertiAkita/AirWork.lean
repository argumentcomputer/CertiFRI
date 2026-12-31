import Cryptix.CertiAkita.AirRequest
import Cryptix.CertiAkita.AirKeyCodec

/-!
# Opt-in AIR profile with extra work on mixing and batching

The mixing draw follows the last row coordinate. Only this draw and the
final column draw receive a distinct BLAKE2b domain and three extra work
bits from the high end of the fourth 128-bit slot. Successful draws keep
the original digest, including the transcript link.
-/

namespace Cryptix.CertiAkita.OuterAir.Work

open Cryptix.CertiBlake2b OuterGkr

def strict {n : Nat} : Key n → Bool
  | .batch .. => true
  | .draw _ _ past _ _ => decide (past.length = n)
  | _ => false

def passes (d : Digest64) : Bool := decide ((Qrom.unpack d).2.2.2.val < 2^125)

def reject : Digest64 := ⟨0,0,0,0,0,0xffffffffffffffff,0,0⟩

theorem reject_none : OuterRound.draw? reject = none := by decide +kernel

def filter {n : Nat} (k : Key n) (d : Digest64) : Digest64 :=
  if strict k && !passes d then reject else d

def freshPersonal := "Ix-Akita-Q2-AI02".toUTF8

def domain {n : Nat} (k : Key n) :=
  if strict k then freshPersonal else k.domain

def raw {n : Nat} (k : Key n) :=
  if strict k then hashWithPersonal freshPersonal k.input else k.blake

def challenge {n : Nat} (k : Key n) := filter k (raw k)

def request? (n : Nat) := requestWith (challenge (n := n))

def verify (n : Nat) := verifyWith (challenge (n := n))

theorem domains :
    [freshPersonal, personal, commitDomain, V2.personal, rootDomain,
      mixDomain, lowDomain, highDomain, OuterRound.personal].Nodup := by decide +kernel

theorem personal_size : freshPersonal.size = 16 := by decide +kernel

variable {n : Nat}

theorem raw_eq (k : Key n) : raw k = hashWithPersonal (domain k) k.input := by
  unfold raw domain
  split <;> first | rfl | exact k.blake_eq

theorem domain_size (k : Key n) : (domain k).size = 16 := by
  unfold domain
  split <;> first | exact personal_size | exact k.domain_size

private def old (d : ByteArray) := if d = freshPersonal then personal else d

private theorem old_domain (k : Key n) : old (domain k) = k.domain := by
  have d : personal ≠ freshPersonal := by decide +kernel
  have t : V2.personal ≠ freshPersonal := by decide +kernel
  cases k <;> simp [domain, strict, old, Key.domain, d, t] <;> grind

theorem input_injective {x y : Key n} (h : (domain x,x.input) = (domain y,y.input)) :
    x = y := by
  have hd := congrArg old (congrArg Prod.fst h)
  have hx := congrArg Prod.snd h
  apply Key.input_injective
  exact Prod.ext ((old_domain x).symm.trans (hd.trans (old_domain y))) hx

theorem framed_injective {x y : Key n} (h : domain x ++ x.input = domain y ++ y.input) :
    x = y := by
  have d := ByteArray.append_inj_left h ((domain_size x).trans (domain_size y).symm)
  rw [d, ByteArray.append_right_inj] at h
  exact input_injective (Prod.ext d h)

end Cryptix.CertiAkita.OuterAir.Work
