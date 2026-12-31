import Cryptix.CertiAkita.OuterGkr

/-!
# Indexed GKR requests

Bind the public anchor, position in the tree and full partial point to
each request. The field and work bits share one 512-bit answer.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2

open Fp128 OuterLogUp Cryptix.CertiBlake2b

abbrev Nonce := {b : ByteArray // b.size = 4}

structure Layer where
  fan : Fan
  n : Nat
  remain : Nat
  anchor : Digest64
  point : List Ext
  small : n < 256
  tailOK : remain < 256
  size : point.length = n

inductive Key where
  | mc (l : Layer) (link : Digest64) (node : Node) (nonce : Nonce)
  | sc (l : Layer) (lam : Ext) (k : OuterRound.Key l.fan.stage l.n)
  | lo (l : Layer) (link : Digest64) (v : Ext) (c : Children) (nonce : Nonce)
  | hi (l : Layer) (lo : Digest64) (c : Children) (nonce : Nonce)

def personal := "Ix-Akita-Q2-GK02".toUTF8

theorem personal_size : personal.size = 16 := by decide +kernel

def octet (v : UInt8) : ByteArray := ByteArray.mk #[v]

def fanTag : Fan → UInt8
  | .two => 2
  | .four => 4

/-- Each request starts with its variant, layer fan, depth, remaining
depth, anchor and the full point of exactly `n` field elements. -/
def Layer.frame (l : Layer) (tail : ByteArray) :=
  octet (fanTag l.fan) ++ (octet l.n.toUInt8 ++ (octet l.remain.toUInt8 ++
    (l.anchor.toBytes ++ (Ext.encodeList l.point ++ tail))))

def childrenFrame (c : Children) (nonce : Nonce) :=
  octet (fanTag c.fan) ++ (c.encode ++ nonce.val)

/-- The child fan is encoded independently of the scheduled fan.
The SC payload includes the entire nested sum-check key. -/
def Key.input : Key → ByteArray
  | .mc l link v nonce => octet 0 ++ l.frame
      (link.toBytes ++ (v.num.encode ++ (v.den.encode ++ nonce.val)))
  | .sc l lam k => octet 1 ++ l.frame (lam.encode ++ k.input)
  | .lo l link v c nonce => octet 2 ++ l.frame
      (link.toBytes ++ (v.encode ++ childrenFrame c nonce))
  | .hi l low c nonce => octet 3 ++ l.frame (low.toBytes ++ childrenFrame c nonce)

def Key.blake (k : Key) := hashWithPersonal personal k.input

def Key.blank : Key :=
  .mc ⟨.two,0,0,.zero,[],by decide,by decide,rfl⟩ .zero emptyLeaf
    ⟨ByteArray.mk #[0,0,0,0],rfl⟩

end Cryptix.CertiAkita.OuterGkr.V2
