import CryptixProofs.CertiFRI.Exec.Zk.WholeProofStreamKey

/-!
# The rounds premise fails on the hiding fixtures

`FriGood.hlen` at the rounds `recRs2` asks for one folding round per roll-in layer:
`(pubSchedule pub).length = rOf pk`. The folding schedule puts a round boundary at every input
height and keeps folding down to the final height, so it has more rounds than there are layers
past the first. When every arity is at most `2 ^ m` and the log arities sum past `rOf pk · m`,
no record is good (`not_friGoodAt_of_sum`), and the good-record condition `HGoodStream` holds only
if every record of the stream run is bad (`bad_of_hGoodStream_of_sum`).

On the three hiding fixtures (`CryptixTest/CertiFRI/Stark/V6ZkRounds.lean` evaluates the schedule and the
layers from the key and the proof bytes):

| fixture                  | schedule                   | layers       | rounds | `rOf` |
|--------------------------|----------------------------|--------------|--------|-------|
| `three_circuit`          | `[1, 1, 1, 1, 1, 1, 1, 1]` | `[7, 6, 5]`  | 8      | 2     |
| `three_circuit_8ary`     | `[1, 1, 3, 3]`             | `[9, 8, 7]`  | 4      | 2     |
| `ultra_compact_400kb_zk` | `[1, 2]`                   | `[10, 9]`    | 2      | 1     |

with `m = 1, 3, 2`: `2 · 1 < 8`, `2 · 3 < 8`, `1 · 2 < 3`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask

variable {w S P WR kOpen mw mo nR : ℕ}

/-- **The good-record condition forces every record of the stream run to be bad** when the
schedule folds further than `rOf pk` rounds of arity at most `2 ^ m` can. -/
theorem bad_of_hGoodStream_of_sum (pk : ProvingKey) (D : NumData (nOf pk) w)
    (pre : StarkChal → Array (Array (Array Ext))) (L : DecodeZk.Layout (nOf pk) w S P (rOf pk))
    (W : AlgWidths) (Dfin : ℕ)
    (Pq : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
      Finset Fp3Model)
    (fuel nF B : ℕ) (oR : Fin (2 ^ kOpen)) {m : ℕ} (hm : ∀ a ∈ pubSchedule pk.pub, a ≤ m)
    (hsum : rOf pk * m < (pubSchedule pk.pub).sum)
    (h : HGoodStream (S := S) (WR := WR) (mw := mw) (mo := mo) (nR := nR) pk D pre L W Dfin Pq
      fuel nF B oR)
    (cl : ByteZk.Claims)
    (σ : SaltRnd nF (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub))
    (ω : Fin B → Digest) :
    DecodeZk.AlgBad oR (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl σ
            ω))) ∨
      DecodeZk.BetaBad (toAlgK pk (toCRec (kOpen := kOpen) (mw := mw) (mo := mo) (nR := nR)
          pk cl (streamChal pk fuel (dummyK (S := S) (P := P) (WR := WR) pk D pre W Dfin) cl σ
            ω))) := by
  by_contra hb
  exact not_friGoodAt_of_sum pk.pub _ _ _ _ _ _ _ hm hsum _ (h cl σ ω hb)

/-- The schedule and the layers of `three_circuit` fold past the layers. -/
theorem fold_past_threeCircuit (pk : ProvingKey)
    (hs : pubSchedule pk.pub = [1, 1, 1, 1, 1, 1, 1, 1]) (hl : pubLayers pk.pub = [7, 6, 5]) :
    (∀ a ∈ pubSchedule pk.pub, a ≤ 1) ∧ rOf pk * 1 < (pubSchedule pk.pub).sum := by
  simp only [rOf, hs, hl]
  decide

/-- The schedule and the layers of `three_circuit_8ary` fold past the layers. -/
theorem fold_past_threeCircuit8ary (pk : ProvingKey)
    (hs : pubSchedule pk.pub = [1, 1, 3, 3]) (hl : pubLayers pk.pub = [9, 8, 7]) :
    (∀ a ∈ pubSchedule pk.pub, a ≤ 3) ∧ rOf pk * 3 < (pubSchedule pk.pub).sum := by
  simp only [rOf, hs, hl]
  decide

/-- The schedule and the layers of `ultra_compact_400kb_zk` fold past the layers. -/
theorem fold_past_ultraCompact (pk : ProvingKey)
    (hs : pubSchedule pk.pub = [1, 2]) (hl : pubLayers pk.pub = [10, 9]) :
    (∀ a ∈ pubSchedule pk.pub, a ≤ 2) ∧ rOf pk * 2 < (pubSchedule pk.pub).sum := by
  simp only [rOf, hs, hl]
  decide

/-- **No record is good at the key of `three_circuit`**, for every circuit of `rOf pk` roll-in
layers, decoding and point sets. -/
theorem not_friGoodAt_threeCircuit (pk : ProvingKey)
    (hs : pubSchedule pk.pub = [1, 1, 1, 1, 1, 1, 1, 1]) (hl : pubLayers pk.pub = [7, 6, 5])
    {n w' S' P' WR' q lg : ℕ} (C₀ : HCircuit GoldilocksField Fp3Model 3 n w' S' P' (rOf pk))
    (NumOf : Rec kOpen mw mo nR q lg → NumFam n w' P') (rd : Fin n → Fin P' → Prop)
    [DecidableRel rd] (dec : (x : Rec kOpen mw mo nR q lg) → HChal (circOf C₀ NumOf x) WR')
    (Q : Rec kOpen mw mo nR q lg → ℕ → Set Fp3Model)
    (Pq : Rec kOpen mw mo nR q lg → ℕ → Finset Fp3Model)
    (sc : Rec kOpen mw mo nR q lg → Fin (rOf pk) → Fp3Model) (x : Rec kOpen mw mo nR q lg) :
    ¬ FriGoodAt C₀ NumOf rd dec (recRs2 pk.pub) Q Pq sc x :=
  have h := fold_past_threeCircuit pk hs hl
  not_friGoodAt_of_sum pk.pub C₀ NumOf rd dec Q Pq sc h.1 h.2 x

/-- **No record is good at the key of `three_circuit_8ary`.** -/
theorem not_friGoodAt_threeCircuit8ary (pk : ProvingKey)
    (hs : pubSchedule pk.pub = [1, 1, 3, 3]) (hl : pubLayers pk.pub = [9, 8, 7])
    {n w' S' P' WR' q lg : ℕ} (C₀ : HCircuit GoldilocksField Fp3Model 3 n w' S' P' (rOf pk))
    (NumOf : Rec kOpen mw mo nR q lg → NumFam n w' P') (rd : Fin n → Fin P' → Prop)
    [DecidableRel rd] (dec : (x : Rec kOpen mw mo nR q lg) → HChal (circOf C₀ NumOf x) WR')
    (Q : Rec kOpen mw mo nR q lg → ℕ → Set Fp3Model)
    (Pq : Rec kOpen mw mo nR q lg → ℕ → Finset Fp3Model)
    (sc : Rec kOpen mw mo nR q lg → Fin (rOf pk) → Fp3Model) (x : Rec kOpen mw mo nR q lg) :
    ¬ FriGoodAt C₀ NumOf rd dec (recRs2 pk.pub) Q Pq sc x :=
  have h := fold_past_threeCircuit8ary pk hs hl
  not_friGoodAt_of_sum pk.pub C₀ NumOf rd dec Q Pq sc h.1 h.2 x

/-- **No record is good at the key of `ultra_compact_400kb_zk`.** -/
theorem not_friGoodAt_ultraCompact (pk : ProvingKey)
    (hs : pubSchedule pk.pub = [1, 2]) (hl : pubLayers pk.pub = [10, 9])
    {n w' S' P' WR' q lg : ℕ} (C₀ : HCircuit GoldilocksField Fp3Model 3 n w' S' P' (rOf pk))
    (NumOf : Rec kOpen mw mo nR q lg → NumFam n w' P') (rd : Fin n → Fin P' → Prop)
    [DecidableRel rd] (dec : (x : Rec kOpen mw mo nR q lg) → HChal (circOf C₀ NumOf x) WR')
    (Q : Rec kOpen mw mo nR q lg → ℕ → Set Fp3Model)
    (Pq : Rec kOpen mw mo nR q lg → ℕ → Finset Fp3Model)
    (sc : Rec kOpen mw mo nR q lg → Fin (rOf pk) → Fp3Model) (x : Rec kOpen mw mo nR q lg) :
    ¬ FriGoodAt C₀ NumOf rd dec (recRs2 pk.pub) Q Pq sc x :=
  have h := fold_past_ultraCompact pk hs hl
  not_friGoodAt_of_sum pk.pub C₀ NumOf rd dec Q Pq sc h.1 h.2 x

end Cryptix.CertiFRI.Zk.WholeProof
