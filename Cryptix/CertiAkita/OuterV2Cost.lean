import Cryptix.CertiAkita.OuterV2
import Cryptix.CertiAkita.OuterHash

/-!
# Indexed GKR challenge sizes and verifier work

Count one BLAKE2b request per successful draw, including every work
nonce. The initialization over the public statement is separate.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cost

def rounds (fan : Fan) (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, j+1 => (262 + n*32 + fan.stage.size + i*32) :: rounds fan n (i+1) j

def folds (fan : Fan) (n : Nat) : List Nat :=
  (169 + n*32 + fan.words*32) ::
    if fan = .four then [137 + n*32 + fan.words*32] else []

def layer (fan : Fan) (n : Nat) :=
  (200 + n*32) :: (rounds fan n 0 n ++ folds fan n)

def schedule : Nat → List Nat
  | 0 => []
  | 1 => layer .two 0
  | d+2 => schedule d ++ layer .four d

def blocks (bytes : Nat) := (bytes - 1) / 128 + 1

def compressions (bits : Nat) := ((schedule bits).map blocks).sum

private theorem rounds_length (fan : Fan) (n i j : Nat) :
    (rounds fan n i j).length = j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [rounds, List.length_cons, ih]

theorem schedule_length (bits : Nat) : (schedule bits).length = queries bits := by
  induction bits using OuterLogUp.layerWidths.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 d ih =>
    rw [schedule, List.length_append, ih, queries, layer, List.length_cons,
      List.length_append, rounds_length]
    rfl

theorem wire_overhead (bits : Nat) :
    byteSize bits = OuterGkr.byteSize bits + 12 * (bits/2) + 8 * (bits%2) := by
  induction bits using OuterLogUp.layerWidths.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 d ih =>
    rw [byteSize, ih, OuterGkr.byteSize, layerSize, show Fan.four.bits = 2 by rfl]
    omega

theorem public_counts :
    (schedule 5).sum = 5037 ∧ compressions 5 = 46 ∧
    (schedule 24).sum = 176160 ∧ compressions 24 = 1470 ∧
    compressions 24 * 50304 = 73946880 := by decide +kernel

end Cryptix.CertiAkita.OuterGkr.V2.Cost
