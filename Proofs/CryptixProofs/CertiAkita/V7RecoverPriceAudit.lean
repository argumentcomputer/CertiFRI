import CryptixProofs.CertiAkita.V7RecoverPricePcs

/-!
# Variable-depth price audit

Lock the exact chain formula, original-oracle union premise,
all 33 terminal paths and the separate numerical allowances.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

/--
info: def Cryptix.CertiAkita.Qrom.Chain.price : ℕ → ℕ → ℝ → ℝ :=
fun Q V ε =>
  have N := Q + 1 + V;
  8 * ↑N ^ 2 * max ε (2 * ↑N / 2 ^ 512) + 2 * ↑V / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Chain.price

/--
info: def Cryptix.CertiAkita.V7.Schedule.terminalRate : ℝ :=
3 / 4 / 2 ^ 268
-/
#guard_msgs (whitespace := lax) in
#print Schedule.terminalRate

/--
info: def Cryptix.CertiAkita.V7.Schedule.physicalPrice : Schedule → ℕ :=
fun x =>
  match x with
  | Schedule.inner => 5400000
  | Schedule.wide => 3000000
  | Schedule.ep1 => 6000000
-/
#guard_msgs (whitespace := lax) in
#print Schedule.physicalPrice

/--
info: def Cryptix.CertiAkita.V7.Schedule.height : Schedule → ℕ :=
fun x =>
  match x with
  | Schedule.inner => 32
  | Schedule.wide => 32
  | Schedule.ep1 => 31
-/
#guard_msgs (whitespace := lax) in
#print Schedule.height

/--
info: def Cryptix.CertiAkita.V7.RecoverPrice.foldRate : Schedule → ℝ :=
fun s => (↑s.physicalPrice + 20) * 2 ^ s.height / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print RecoverPrice.foldRate

/--
info: def Cryptix.CertiAkita.V7.RecoverPrice.tensorRate : Schedule → ℝ :=
fun s => 32 * ((↑s.physicalPrice + 20) * 2 ^ s.height) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print RecoverPrice.tensorRate

/--
info: def Cryptix.CertiAkita.V7.RecoverPrice.priced : Schedule → ℕ → ℝ :=
fun s Q =>
  Qrom.Chain.price Q 7 (RecoverPrice.tensorRate s) + ∑ i, Qrom.Chain.price Q (7 + ↑i + 1) (RecoverPrice.foldRate s) +
    ∑ k, Qrom.Chain.price Q (7 + ↑k + 1) Schedule.terminalRate
-/
#guard_msgs (whitespace := lax) in
#print RecoverPrice.priced

/--
info: @RecoverPrice.path : ∀ {Q N V : ℕ} {ε : ℝ},
  0 ≤ ε →
    V ≤ 100 → Q + 101 ≤ N → N ≤ 2 ^ 64 → Qrom.Chain.price Q V ε ≤ (8 * 2 ^ 256 * ε + 1 / 2 ^ 187) * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.path

/--
info: @RecoverPrice.terminal : ∀ {Q N : ℕ} (k : Fin 33),
  Q + 101 ≤ N → N ≤ 2 ^ 64 → Qrom.Chain.price Q (7 + ↑k + 1) Schedule.terminalRate ≤ 13 / 256 / 33 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.terminal

/--
info: @RecoverPrice.depths : ∀ {Q N : ℕ},
  Q + 101 ≤ N → N ≤ 2 ^ 64 → ∑ k, Qrom.Chain.price Q (7 + ↑k + 1) Schedule.terminalRate ≤ 13 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.depths

/--
info: @RecoverPrice.union : ∀ {Q : ℕ} {X W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  {M : Qrom.Prover X WireHash.Reply W} {P : W → (X → WireHash.Reply) → Prop} {I : Type} [inst_3 : Fintype I]
  {branch : I → W → (X → WireHash.Reply) → Prop},
  (∀ (w : W) (T : X → WireHash.Reply), P w T → ∃ i, branch i w T) →
    Qrom.probability M Qrom.xor Q P ≤ ∑ i, Qrom.probability M Qrom.xor Q (branch i)
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.union

/--
info: @RecoverPrice.total : ∀ {Q N : ℕ} {X W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  {M : Qrom.Prover X WireHash.Reply W} {P : W → (X → WireHash.Reply) → Prop}
  {branch : Fin 33 → W → (X → WireHash.Reply) → Prop},
  (∀ (k : Fin 33), Qrom.probability M Qrom.xor Q (branch k) ≤ Qrom.Chain.price Q (7 + ↑k + 1) Schedule.terminalRate) →
    (∀ (w : W) (T : X → WireHash.Reply), P w T → ∃ k, branch k w T) →
      Q + 101 ≤ N → N ≤ 2 ^ 64 → Qrom.probability M Qrom.xor Q P ≤ 13 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.total

/--
info: RecoverPrice.fold_nonneg : ∀ (s : Schedule), 0 ≤ RecoverPrice.foldRate s
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.fold_nonneg

/--
info: RecoverPrice.tensor_nonneg : ∀ (s : Schedule), 0 ≤ RecoverPrice.tensorRate s
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.tensor_nonneg

/--
info: RecoverPrice.tensor_eq : ∀ (s : Schedule), RecoverPrice.tensorRate s = 32 * RecoverPrice.foldRate s
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.tensor_eq

/--
info: RecoverPrice.coefficient : ∀ (s : Schedule), 32 * (8 * 2 ^ 256 * RecoverPrice.foldRate s + 1 / 2 ^ 187) ≤ 83 / 256
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.coefficient

/--
info: RecoverPrice.tensor_any : ∀ (s : Schedule) {Q N V : ℕ},
  V ≤ 100 → Q + 101 ≤ N → N ≤ 2 ^ 64 → Qrom.Chain.price Q V (RecoverPrice.tensorRate s) ≤ 83 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.tensor_any

/--
info: RecoverPrice.tensor_price : ∀ (s : Schedule) {Q N : ℕ},
  Q + 101 ≤ N → N ≤ 2 ^ 64 → Qrom.Chain.price Q 7 (RecoverPrice.tensorRate s) ≤ 83 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.tensor_price

/--
info: RecoverPrice.fold_any : ∀ (s : Schedule) {Q N V : ℕ},
  V ≤ 100 → Q + 101 ≤ N → N ≤ 2 ^ 64 → Qrom.Chain.price Q V (RecoverPrice.foldRate s) ≤ 83 / 256 / 32 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.fold_any

/--
info: RecoverPrice.fold_sum : ∀ (s : Schedule) {Q N : ℕ} (length : Fin 32 → ℕ),
  (∀ (i : Fin 32), length i ≤ 100) →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 → ∑ i, Qrom.Chain.price Q (length i) (RecoverPrice.foldRate s) ≤ 83 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.fold_sum

/--
info: RecoverPrice.fold_price : ∀ (s : Schedule) {Q N : ℕ},
  Q + 101 ≤ N →
    N ≤ 2 ^ 64 → ∑ i, Qrom.Chain.price Q (7 + ↑i + 1) (RecoverPrice.foldRate s) ≤ 83 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.fold_price

/--
info: RecoverPrice.combined : ∀ (s : Schedule) {Q N : ℕ},
  Q + 101 ≤ N → N ≤ 2 ^ 64 → RecoverPrice.priced s Q ≤ 179 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.combined

/--
info: @RecoverPrice.dynamic_room : ∀ {Q N : ℕ} {sys : System5},
  MainPrice.check sys = true →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 →
        (14 / 256 - 1220609 / 2 ^ 40) * WireHash.share N ≤
          MainPrice.remaining sys Index.dynamicBounds Q N - RecoverPrice.priced (Profile.schedule sys) Q
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.dynamic_room

/--
info: @RecoverPrice.dynamic_budget : ∀ {Q N : ℕ} {sys : System5},
  MainPrice.check sys = true →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 →
        MainPrice.total sys Index.dynamicBounds Q +
            (RecoverPrice.priced (Profile.schedule sys) Q + 13 / 256 * WireHash.share N) ≤
          193 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @RecoverPrice.dynamic_budget

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.path

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.terminal

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.depths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.depths

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.union

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.total

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.fold_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.fold_nonneg

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.tensor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.tensor_nonneg

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.tensor_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.tensor_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.coefficient

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.tensor_any' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.tensor_any

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.tensor_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.tensor_price

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.fold_any' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.fold_any

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.fold_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.fold_sum

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.fold_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.fold_price

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.combined

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.dynamic_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.dynamic_room

/--
info: 'Cryptix.CertiAkita.V7.RecoverPrice.dynamic_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverPrice.dynamic_budget
