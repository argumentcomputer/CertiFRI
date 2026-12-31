import Cryptix.CertiAkita.OuterV2
import Cryptix.CertiAkita.AirMle

/-!
# Keys for the committed arithmetic trace

The row count and public statement are fixed by the verifier. The GKR
queries keep their existing personalization. All subsequent requests
carry the original GKR claim and point.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiBlake2b

structure Head (n : Nat) where
  anchor : Digest64
  state : OuterGkr.State
  size : state.point.length = n+5

variable {n : Nat}

def Head.z (h : Head n) := h.state.point.take n
def Head.col (h : Head n) := h.state.point.drop n

inductive Key (n : Nat) where
  | tree (k : V2.Key)
  | draw (h : Head n) (link : Digest64) (past : List Ext) (bound : past.length ≤ n)
      (nonce : V2.Nonce)
  | sc (h : Head n) (ys : List Ext) (len : ys.length = n) (lam : Ext)
      (k : OuterRound.Key .air n)
  | batch (h : Head n) (link : Digest64) (point : List Ext) (len : point.length = n)
      (targets : List Ext) (width : targets.length = 32) (nonce : V2.Nonce)

abbrev Oracle (n : Nat) := Key n → Digest64

def personal := "Ix-Akita-Q2-AI01".toUTF8

theorem personal_size : personal.size = 16 := by decide +kernel

/-- The original GKR state supplies both coordinates of the incoming
node and all row and column challenges. The schedule fixes `n`. -/
def Head.frame (h : Head n) (tail : ByteArray) : ByteArray :=
  le 1 n ++ (h.anchor.toBytes ++ (h.state.link.toBytes ++
    (h.state.node.num.encode ++ (h.state.node.den.encode ++
      (Ext.encodeList h.state.point ++ tail)))))

def Key.domain : Key n → ByteArray
  | .tree _ => V2.personal
  | _ => personal

/-- The three AIR tags precede the common head. The nested sum-check
request keeps its original packet, nonce and prior challenges intact. -/
def Key.input : Key n → ByteArray
  | .tree k => k.input
  | .draw h link past _ nonce => V2.octet 0 ++
      h.frame (link.toBytes ++ (Ext.encodeList past ++ nonce.val))
  | .sc h ys _ lam k => V2.octet 1 ++
      h.frame (Ext.encodeList ys ++ (lam.encode ++ k.input))
  | .batch h link point _ targets _ nonce => V2.octet 2 ++
      h.frame (link.toBytes ++ (Ext.encodeList point ++ (Ext.encodeList targets ++ nonce.val)))

def Key.blake : Key n → Digest64
  | .tree k => k.blake
  | k => hashWithPersonal personal k.input

def Key.blank (n : Nat) : Key n := .tree V2.Key.blank

end Cryptix.CertiAkita.OuterAir
