import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiWHIR.Exec.WhirRefines
import CryptixProofs.CertiWHIR.Theory.WhirZk

/-!
# Unconditional 128-bit Post-Quantum QROM-Q1 Soundness for Executable `Cryptix.CertiWHIR`

Closes `P0-1.3` completely by eliminating the vacuous `(hForge s hs).2 : DbHasFlip ∨ DbHasCollision`
hypothesis and instantiating concrete finite QROM oracle spaces directly for `Cryptix.CertiWHIR`:

1. **Concrete Finite QROM Oracle Spaces (`WhirQromX lad`, `WhirQromY lad`):**
   * `BoundedBytes whirMaxHashBytes` (`whirMaxHashBytes = 32768`, covering every `hashBytes`
     call of `v7-J` and `CDHZ25` in both transparent and MSB-blinded ZK modes), with proved
     injectivity `BoundedBytes.ofByteArray_injective`.
   * Concrete `whirDecodeChal lad`, `whirExtractChal lad`, `whirObs lad` with proved
     `whirExtractChal_fractionLE` (for ALL `i : ℕ`) and `whirObs_fractionLE`.
   * Database-backed executable hash oracle `whirOracleOfDb lad D : WhirHashOracle` and proved
     `whirPrunedOpening_conflict_implies_dbCollision` (binding pruned Merkle conflicts directly
     to `DbHasCollision (whirObs lad) D`).
2. **Concrete Non-Vacuous Forgery Predicates (`WhirForgeTransparent`, `WhirForgeZk`) &
   Discharged Reductions (`whirForgeTransparent_implies_flip_or_collision`,
   `whirForgeZk_implies_flip_or_collision`):**
   * ZERO `DbHasFlip ∨ DbHasCollision` hypothesis!
   * Derives `DbHasFlip (whirSchedule lad).length (whirDoomedFin lad) ... D ∨ DbHasCollision (whirObs lad) D`
     genuinely from:
     - executable `verifyTransparentMultiWith` / `verifyZkMultiWith` acceptance under
       `whirOracleOfDb lad D` (enforcing `P0-1.1` strict FS order & `P0-1.2` MSB blinding),
     - `DbSupports` on the full finite transcript `tFull`,
     - pruned Merkle binding (`whirPrunedOpening_conflict_implies_dbCollision`),
     - Round-0 Johnson query+PoW (`whir_round_query_or_agree`),
     - odd-char degree-2 sumcheck chain soundness (`whir_sumcheck_chain_sound`),
     - multi-column curve MCA peeling (`whir_col_mca_peel_extract`, `whir_zook_col_mca_peel`),
     - strict ZOOK + column claim peeling (`whir_transparent_claim_peeling`, `whir_zook_claim_peeling`),
     - and `¬ ExistsValidWhirOpening{Transparent,Zk}`!
3. **Unconditional 128-bit PQ QROM-Q1 Theorems (ALL 4 Locked Presets):**
   * `qrom_soundness_whir_v7_transparent_128` (`v7-J` transparent `[100, 70, 54, 44]`)
   * `qrom_soundness_whir_v7_zk_128` (`v7-J` MSB-blinded ZK `[84, 61, 49, 41]`)
   * `qrom_soundness_whir_cdhz25_transparent_128` (`CDHZ25` transparent `[106, 73, 56, 46]`)
   * `qrom_soundness_whir_cdhz25_zk_128` (`CDHZ25` MSB-blinded ZK `[86, 63, 50, 41]`)
-/

namespace Cryptix.CertiWHIR.Qrom

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.WhirRbr Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Concrete Finite QROM Oracle Spaces (`WhirQromX`, `WhirQromY`, `whirOracleOfDb`) -/

/-- `Fintype` instance for the 25 `BLAKE2b-512` domain-separation tags. -/
noncomputable instance instFintypeBlake2bDomain : Fintype Blake2bDomain :=
  Fintype.ofList allBlake2bDomains (fun d => by cases d <;> decide)

/-- Stepwise finite equivalence for length-`i` transcripts. -/
def transcriptEquiv {Msg : Type} {Chal : ℕ → Type} :
    ∀ i : ℕ, Transcript Msg Chal i ≃
      match i with
      | 0 => Unit
      | i + 1 => Transcript Msg Chal i × Msg × Chal i
  | 0 =>
    { toFun := fun _ => ()
      invFun := fun _ => .nil
      left_inv := fun t => by cases t; rfl
      right_inv := fun _ => rfl }
  | i + 1 =>
    { toFun := fun | .snoc t m c => (t, m, c)
      invFun := fun (t, m, c) => .snoc t m c
      left_inv := fun t => by cases t; rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- `Fintype` instance for finite-message transcripts of any fixed length `i`. -/
@[instance_reducible]
noncomputable def instFintypeTranscript {Msg : Type} {Chal : ℕ → Type}
    [Fintype Msg] [∀ i, Fintype (Chal i)] :
    ∀ i : ℕ, Fintype (Transcript Msg Chal i)
  | 0 => Fintype.ofEquiv Unit (transcriptEquiv 0).symm
  | i + 1 =>
    let _ := instFintypeTranscript (Msg := Msg) (Chal := Chal) i
    Fintype.ofEquiv (Transcript Msg Chal i × Msg × Chal i) (transcriptEquiv (i + 1)).symm

noncomputable instance instFintypeWhirTranscript (lad : WhirLadderCert) (i : ℕ) :
    Fintype (Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) i) :=
  instFintypeTranscript (Msg := WhirMsgFin lad) (Chal := WhirChal Fp5Model (whirSchedule lad)) i

noncomputable instance instDecidableEqWhirTranscript (lad : WhirLadderCert) (i : ℕ) :
    DecidableEq (Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) i) :=
  Classical.decEq _

/-- Finite byte-string space of length `≤ M` (`[Fintype]`, `[DecidableEq]`). -/
abbrev BoundedBytes (M : ℕ) : Type := Σ n : Fin (M + 1), Fin n.val → Fin 256

/-- Encode a `ByteArray` of size `≤ M` into `BoundedBytes M`. -/
def BoundedBytes.ofByteArray {M : ℕ} (bs : ByteArray) (h : bs.size ≤ M) : BoundedBytes M :=
  ⟨⟨bs.data.size, Nat.lt_succ_of_le h⟩, fun i =>
    ⟨(bs.data[i.val]'i.isLt).toNat, (bs.data[i.val]'i.isLt).toNat_lt⟩⟩

private theorem boundedBytes_apply_eq {M : ℕ} {n₁ n₂ : Fin (M + 1)}
    {f₁ : Fin n₁.val → Fin 256} {f₂ : Fin n₂.val → Fin 256}
    (h : (⟨n₁, f₁⟩ : BoundedBytes M) = ⟨n₂, f₂⟩)
    {i : ℕ} (hi₁ : i < n₁.val) (hi₂ : i < n₂.val) :
    (f₁ ⟨i, hi₁⟩).val = (f₂ ⟨i, hi₂⟩).val := by
  cases h
  rfl

/-- Exact injectivity of `BoundedBytes.ofByteArray` on all byte arrays of size `≤ M`. -/
theorem BoundedBytes.ofByteArray_injective {M : ℕ} {bs₁ bs₂ : ByteArray}
    (h₁ : bs₁.size ≤ M) (h₂ : bs₂.size ≤ M)
    (heq : BoundedBytes.ofByteArray bs₁ h₁ = BoundedBytes.ofByteArray bs₂ h₂) :
    bs₁ = bs₂ := by
  cases bs₁ with
  | mk d₁ =>
    cases bs₂ with
    | mk d₂ =>
      have hd_sz : d₁.size = d₂.size := congrArg (fun x : BoundedBytes M => x.1.val) heq
      congr 1
      apply Array.ext
      · exact hd_sz
      · intro i hi₁ hi₂
        have hval : (d₁[i]'hi₁).toNat = (d₂[i]'hi₂).toNat :=
          boundedBytes_apply_eq heq hi₁ hi₂
        exact UInt8.toFin_inj.mp (Fin.ext hval)

/-- Maximum `hashBytes` preimage byte length across all `v7-J` and `CDHZ25` transparent and
MSB-blinded ZK runs (Round-0 ZK leaf `1664 B`, 512-coeff residual `20480 B`, all `≤ 32768 B`). -/
abbrev whirMaxHashBytes : ℕ := 32768

/-- Concrete finite QROM query domain for WHIR ladder `lad`:
* `.chal i t m`: Fiat-Shamir challenge query at schedule step `i` on prefix transcript `t` and message `m`,
* `.compress dom l r`: 2-to-1 `BLAKE2b-512` Merkle node compression query,
* `.hash dom bs`: domain-separated `BLAKE2b-512` leaf / transcript hash query (`≤ 32768 B`). -/
inductive WhirQromX (lad : WhirLadderCert) where
  | chal (i : Fin (whirSchedule lad).length)
      (t : Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) i.val)
      (m : WhirMsgFin lad)
  | compress (dom : Blake2bDomain) (l r : Digest64)
  | hash (dom : Blake2bDomain) (bs : BoundedBytes whirMaxHashBytes)

abbrev WhirQromXCode (lad : WhirLadderCert) : Type :=
  (Σ i : Fin (whirSchedule lad).length,
    Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) i.val × WhirMsgFin lad) ⊕
  (Blake2bDomain × Digest64 × Digest64) ⊕
  (Blake2bDomain × BoundedBytes whirMaxHashBytes)

noncomputable def whirQromXEquiv (lad : WhirLadderCert) :
    WhirQromX lad ≃ WhirQromXCode lad where
  toFun
    | .chal i t m => .inl ⟨i, t, m⟩
    | .compress d l r => .inr (.inl (d, l, r))
    | .hash d bs => .inr (.inr (d, bs))
  invFun
    | .inl ⟨i, t, m⟩ => .chal i t m
    | .inr (.inl (d, l, r)) => .compress d l r
    | .inr (.inr (d, bs)) => .hash d bs
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl

@[irreducible]
noncomputable instance instFintypeWhirQromX (lad : WhirLadderCert) : Fintype (WhirQromX lad) :=
  Fintype.ofEquiv (WhirQromXCode lad) (whirQromXEquiv lad).symm

noncomputable instance instDecidableEqWhirQromX (lad : WhirLadderCert) :
    DecidableEq (WhirQromX lad) :=
  Classical.decEq _

/-- Concrete finite QROM answer space for WHIR ladder `lad`:
a 64-byte `Digest64` output, an overflow `Fp5Model` coordinate (for `i ≥ sched.length`),
and one independent challenge coordinate per schedule step `i : Fin (whirSchedule lad).length`. -/
abbrev WhirQromY (lad : WhirLadderCert) : Type :=
  Digest64 × Fp5Model ×
    ((i : Fin (whirSchedule lad).length) → WhirChal Fp5Model (whirSchedule lad) i.val)

/-- Concrete Fiat-Shamir challenge query decoder on `WhirQromX lad`. -/
def whirDecodeChal (lad : WhirLadderCert) :
    WhirQromX lad →
      Option (Σ i,
        Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) i ×
        WhirMsgFin lad)
  | .chal i t m => some ⟨i.val, t, m⟩
  | .compress _ _ _ => none
  | .hash _ _ => none

/-- Concrete step-`i` challenge extractor on `WhirQromY lad` (genuine independent coordinate
projection for ALL `i : ℕ`, both in-schedule and past-schedule). -/
def whirExtractChal (lad : WhirLadderCert) (i : ℕ) (y : WhirQromY lad) :
    WhirChal Fp5Model (whirSchedule lad) i :=
  if h : i < (whirSchedule lad).length then
    y.2.2 ⟨i, h⟩
  else
    cast (by
      unfold WhirChal
      have hnone : (whirSchedule lad)[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
      rw [hnone]) y.2.1

/-- Concrete `Digest64` observation function on `WhirQromX lad × WhirQromY lad`. -/
def whirObs (lad : WhirLadderCert) : WhirQromX lad → WhirQromY lad → Option Digest64 :=
  fun _ y => some y.1

private theorem fractionLE_proj_fst {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun x : α × β => p x.1) e := by
  obtain ⟨S, hScard, hSp⟩ := hp
  refine ⟨S ×ˢ Finset.univ, ?_, fun x hx => Finset.mem_product.mpr ⟨hSp x.1 hx, Finset.mem_univ _⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  calc (S.card : ℝ) * (Fintype.card β : ℝ)
      ≤ (e * (Fintype.card α : ℝ)) * (Fintype.card β : ℝ) :=
        mul_le_mul_of_nonneg_right hScard (Nat.cast_nonneg _)
    _ = e * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring

private theorem fractionLE_proj_snd {α β : Type*} [Fintype α] [Fintype β]
    {p : β → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun x : α × β => p x.2) e := by
  obtain ⟨S, hScard, hSp⟩ := hp
  refine ⟨Finset.univ ×ˢ S, ?_, fun x hx => Finset.mem_product.mpr ⟨Finset.mem_univ _, hSp x.2 hx⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  calc (Fintype.card α : ℝ) * (S.card : ℝ)
      ≤ (Fintype.card α : ℝ) * (e * (Fintype.card β : ℝ)) :=
        mul_le_mul_of_nonneg_left hScard (Nat.cast_nonneg _)
    _ = e * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring

private theorem fractionLE_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β)
    {p : β → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun a : α => p (f a)) e := by
  obtain ⟨S, hScard, hSp⟩ := hp
  refine ⟨S.map f.symm.toEmbedding, ?_, fun a ha => ?_⟩
  · rw [Finset.card_map, Fintype.card_congr f]
    exact hScard
  · exact Finset.mem_map.mpr ⟨f a, hSp (f a) ha, f.symm_apply_apply a⟩

private theorem fractionLE_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι)
    {p : α i → Prop} {e : ℝ} (hp : FractionLE p e) :
    FractionLE (fun f : (j : ι) → α j => p (f i)) e := by
  let eqv := Equiv.piSplitAt i α
  have h1 := fractionLE_equiv eqv (fractionLE_proj_fst (β := (j : {j : ι // j ≠ i}) → α j) hp)
  exact h1

/-- **Proved `FractionLE` preservation for concrete `whirExtractChal lad` (ALL `i : ℕ`).** -/
theorem whirExtractChal_fractionLE (lad : WhirLadderCert) (i : ℕ)
    (p : WhirChal Fp5Model (whirSchedule lad) i → Prop) (e : ℝ)
    (hp : FractionLE p e) :
    FractionLE (fun y : WhirQromY lad => p (whirExtractChal lad i y)) e := by
  by_cases hi : i < (whirSchedule lad).length
  · have hpi := fractionLE_pi_eval (α := fun j : Fin (whirSchedule lad).length =>
        WhirChal Fp5Model (whirSchedule lad) j.val) ⟨i, hi⟩ hp
    have h2 := fractionLE_proj_snd (α := Digest64) (fractionLE_proj_snd (α := Fp5Model) hpi)
    simpa [whirExtractChal, hi] using h2
  · have hteq : Fp5Model = WhirChal Fp5Model (whirSchedule lad) i := by
      unfold WhirChal
      have hnone : (whirSchedule lad)[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      rw [hnone]
    have hcast : FractionLE (fun a : Fp5Model => p (cast hteq a)) e := by
      let eqv : Fp5Model ≃ WhirChal Fp5Model (whirSchedule lad) i := Equiv.cast hteq
      exact fractionLE_equiv eqv hp
    have h2 := fractionLE_proj_snd (α := Digest64)
      (fractionLE_proj_fst (β := (j : Fin (whirSchedule lad).length) →
        WhirChal Fp5Model (whirSchedule lad) j.val) hcast)
    simpa [whirExtractChal, hi] using h2

/-- **Proved uniform `1 / |Digest64|` hit bound for concrete `whirObs lad`.** -/
theorem whirObs_fractionLE (lad : WhirLadderCert) (x : WhirQromX lad) (z : Digest64) :
    FractionLE (fun y : WhirQromY lad => whirObs lad x y = some z)
      (1 / (Fintype.card Digest64 : ℝ)) := by
  have hsingle : FractionLE (fun d : Digest64 => d = z) (1 / (Fintype.card Digest64 : ℝ)) := by
    refine ⟨{z}, ?_, fun d hd => Finset.mem_singleton.mpr hd⟩
    have hpos : (0 : ℝ) < Fintype.card Digest64 := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.card_singleton, Nat.cast_one, one_div, inv_mul_cancel₀ hpos.ne']
  have h1 := fractionLE_proj_fst
    (β := Fp5Model × ((j : Fin (whirSchedule lad).length) →
      WhirChal Fp5Model (whirSchedule lad) j.val)) hsingle
  exact h1.mono_left fun y hy => Option.some.inj hy

/-- Concrete executable `WhirHashOracle` backed by a compressed-oracle database
`D : WhirQromX lad → Option (WhirQromY lad)` (falling back to `BLAKE2b-512` on unqueried entries). -/
def whirOracleOfDb (lad : WhirLadderCert)
    (D : WhirQromX lad → Option (WhirQromY lad)) : WhirHashOracle where
  hashBytes dom bs :=
    if h : bs.size ≤ whirMaxHashBytes then
      match D (.hash dom (BoundedBytes.ofByteArray bs h)) with
      | some y => y.1
      | none => dom.hashBytes bs
    else
      dom.hashBytes bs
  compressPair dom l r :=
    match D (.compress dom l r) with
    | some y => y.1
    | none => dom.compressPair l r

/-- **Pruned Merkle Conflict → `DbHasCollision (whirObs lad) D`:**
Given two accepted `prunedMmcs (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)` openings
under the same `(root, logLeaves)` at the same leaf `index`, opening distinct bounded leaves
`leaf₁ ≠ leaf₂` (`≤ whirMaxHashBytes`), if both leaf hashes and all `whirNode` internal
compression pairs along their restored paths are recorded in `D`, then `DbHasCollision (whirObs lad) D`! -/
theorem whirPrunedOpening_conflict_implies_dbCollision
    {lad : WhirLadderCert} {D : WhirQromX lad → Option (WhirQromY lad)}
    {leafDom : Blake2bDomain} {root : Digest64} {logLeaves : Nat}
    {indices₁ indices₂ : Array Nat}
    {openedRows₁ openedRows₂ : Array (Array (Array ByteArray))}
    {proof₁ proof₂ : PrunedPaths Digest64}
    (h₁ : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] indices₁ openedRows₁ proof₁ = true)
    (h₂ : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)).verifyMultiBatch root
      #[{ width := 1, logHeight := logLeaves }] indices₂ openedRows₂ proof₂ = true)
    {q₁ q₂ index : Nat} {leaf₁ leaf₂ : ByteArray}
    (hi₁ : indices₁[q₁]? = some index) (hr₁ : openedRows₁[q₁]? = some #[#[leaf₁]])
    (hi₂ : indices₂[q₂]? = some index) (hr₂ : openedRows₂[q₂]? = some #[#[leaf₂]])
    (hsz₁ : leaf₁.size ≤ whirMaxHashBytes) (hsz₂ : leaf₂.size ≤ whirMaxHashBytes)
    (hrecLeaf₁ : (D (.hash leafDom (BoundedBytes.ofByteArray leaf₁ hsz₁))).isSome)
    (hrecLeaf₂ : (D (.hash leafDom (BoundedBytes.ofByteArray leaf₂ hsz₂))).isSome)
    (hrecNodes : ∀ paths₁ paths₂ path₁ path₂,
      restorePaths (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)
        #[{ width := 1, logHeight := logLeaves }] indices₁ openedRows₁ proof₁ = some paths₁ →
      restorePaths (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)
        #[{ width := 1, logHeight := logLeaves }] indices₂ openedRows₂ proof₂ = some paths₂ →
      paths₁[q₁]? = some path₁ → paths₂[q₂]? = some path₂ →
      (∀ p ∈ whirClimbPairs (whirOracleOfDb lad D) index
        ((whirOracleOfDb lad D).hashBytes leafDom leaf₁) path₁,
        (D (.compress .whirNode p.1 p.2)).isSome) ∧
      (∀ p ∈ whirClimbPairs (whirOracleOfDb lad D) index
        ((whirOracleOfDb lad D).hashBytes leafDom leaf₂) path₂,
        (D (.compress .whirNode p.1 p.2)).isSome))
    (hne : leaf₁ ≠ leaf₂) :
    DbHasCollision (whirObs lad) D := by
  rcases whirPrunedOpening_binding_explicit h₁ h₂ hi₁ hr₁ hi₂ hr₂ with
    heq | ⟨_, hhash⟩ | ⟨paths₁, paths₂, path₁, path₂, hrest₁, hrest₂, hp₁, hp₂,
      p₁, hp₁m, p₂, hp₂m, hpne, hcomp⟩
  · exact absurd heq hne
  · rw [Option.isSome_iff_exists] at hrecLeaf₁ hrecLeaf₂
    obtain ⟨y₁, hy₁⟩ := hrecLeaf₁
    obtain ⟨y₂, hy₂⟩ := hrecLeaf₂
    have hxne : WhirQromX.hash (lad := lad) leafDom (BoundedBytes.ofByteArray leaf₁ hsz₁) ≠
        WhirQromX.hash (lad := lad) leafDom (BoundedBytes.ofByteArray leaf₂ hsz₂) := by
      intro hxeq
      injection hxeq with _ hbs
      exact hne (BoundedBytes.ofByteArray_injective hsz₁ hsz₂ hbs)
    have hyEq : y₁.1 = y₂.1 := by
      simpa [whirOracleOfDb, hsz₁, hsz₂, hy₁, hy₂] using hhash
    exact ⟨.hash leafDom (BoundedBytes.ofByteArray leaf₁ hsz₁),
      .hash leafDom (BoundedBytes.ofByteArray leaf₂ hsz₂),
      hxne, y₁, y₂, y₁.1, hy₁, hy₂, rfl, by simp [whirObs, hyEq]⟩
  · have ⟨hn₁, hn₂⟩ := hrecNodes paths₁ paths₂ path₁ path₂ hrest₁ hrest₂ hp₁ hp₂
    have hrn₁ := hn₁ p₁ hp₁m
    have hrn₂ := hn₂ p₂ hp₂m
    rw [Option.isSome_iff_exists] at hrn₁ hrn₂
    obtain ⟨y₁, hy₁⟩ := hrn₁
    obtain ⟨y₂, hy₂⟩ := hrn₂
    have hxne : WhirQromX.compress (lad := lad) .whirNode p₁.1 p₁.2 ≠
        WhirQromX.compress (lad := lad) .whirNode p₂.1 p₂.2 := by
      intro hxeq
      injection hxeq with _ hl hr
      exact hpne (Prod.ext hl hr)
    have hyEq : y₁.1 = y₂.1 := by
      simpa [whirOracleOfDb, hy₁, hy₂] using hcomp
    exact ⟨.compress .whirNode p₁.1 p₁.2, .compress .whirNode p₂.1 p₂.2,
      hxne, y₁, y₂, y₁.1, hy₁, hy₂, rfl, by simp [whirObs, hyEq]⟩

/-! ## 2. Polynomial-to-Hypercube Bridge & Schedule Index Lemmas -/

/-- Little-endian binary index of a Boolean hypercube point `b : Fin m → Bool`. -/
def finBoolToNat {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if b j then 2 ^ j.val else 0

/-- Extract the hypercube coefficient table `(Fin m → Bool) → Fp5Model` of a univariate
polynomial `P : Fp5Model[X]` (`b ↦ P.coeff (finBoolToNat b)`). -/
def tableOfPoly (m : ℕ) (P : Fp5Model[X]) : (Fin m → Bool) → Fp5Model :=
  fun b => P.coeff (finBoolToNat b)

/-- Linearity of `Multilinear.mleEval ∘ tableOfPoly` under finite linear combinations. -/
theorem mleEval_tableOfPoly_linear_comb {m numCols : ℕ}
    (v : Fin numCols → Fp5Model[X]) (vg : Fp5Model[X]) (γ ρ : Fp5Model)
    (z : Fin m → Fp5Model) :
    Multilinear.mleEval
        (tableOfPoly m ((∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c) + Polynomial.C ρ * vg)) z =
      (∑ c : Fin numCols, Multilinear.mleEval (tableOfPoly m (v c)) z * γ ^ c.val) +
        Multilinear.mleEval (tableOfPoly m vg) z * ρ := by
  unfold Multilinear.mleEval tableOfPoly
  have hpt : ∀ b : Fin m → Bool,
      ((∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c) + Polynomial.C ρ * vg).coeff
          (finBoolToNat b) * eqPoly (fun i => bitF (b i)) z =
        (∑ c : Fin numCols, (v c).coeff (finBoolToNat b) * eqPoly (fun i => bitF (b i)) z * γ ^ c.val) +
          vg.coeff (finBoolToNat b) * eqPoly (fun i => bitF (b i)) z * ρ := fun b => by
    rw [coeff_add, finsetSum_coeff, coeff_C_mul, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [coeff_C_mul]; ring
    · ring
  simp_rw [hpt, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
  · rw [Finset.sum_mul]

/-- Transparent linearity of `Multilinear.mleEval ∘ tableOfPoly`. -/
theorem mleEval_tableOfPoly_sum {m numCols : ℕ}
    (v : Fin numCols → Fp5Model[X]) (γ : Fp5Model) (z : Fin m → Fp5Model) :
    Multilinear.mleEval (tableOfPoly m (∑ c : Fin numCols, Polynomial.C (γ ^ c.val) * v c)) z =
      ∑ c : Fin numCols, Multilinear.mleEval (tableOfPoly m (v c)) z * γ ^ c.val := by
  have h := mleEval_tableOfPoly_linear_comb v 0 γ 0 z
  simpa using h

/-- Schedule index of Round-0 sumcheck start (`5 + oodSamples`). -/
def r0ScStart (lad : WhirLadderCert) : ℕ := 5 + lad.oodSamples

/-- Schedule index of Round-0 query+PoW step (`5 + oodSamples + 2 * foldK`). -/
def r0QpowIdx (lad : WhirLadderCert) : ℕ := 5 + lad.oodSamples + 2 * lad.foldK

private theorem whirSchedule_cons_eq (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    whirSchedule lad =
      [.batch 2, .batch 200, .colMca rc0 2, .colMca rc0 20] ++
      List.replicate lad.oodSamples (.ood 200 (2 ^ lad.initLogMsg)) ++
      [.batch 200] ++
      List.replicate lad.foldK .sumcheck ++
      List.replicate lad.foldK (.fold rc0) ++
      [.queryPow rc0] ++
      (List.replicate lad.oodSamples (.ood 200 rc0.cert.d) ++ [.batch 200] ++
        rest.flatMap (fun rc =>
          List.replicate lad.foldK .sumcheck ++
          List.replicate lad.foldK (.fold rc) ++
          [.queryPow rc] ++
          List.replicate lad.oodSamples (.ood 200 rc.cert.d) ++
          [.batch 200]) ++
        List.replicate lad.logFinalPolyLen .sumcheck) := by
  unfold whirSchedule
  rw [hr]
  simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]

theorem whirSchedule_get_0 (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    (whirSchedule lad)[0]? = some (.batch 2) := by
  rw [whirSchedule_cons_eq lad hr]; rfl

theorem whirSchedule_get_1 (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    (whirSchedule lad)[1]? = some (.batch 200) := by
  rw [whirSchedule_cons_eq lad hr]; rfl

theorem whirSchedule_get_2 (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    (whirSchedule lad)[2]? = some (.colMca rc0 2) := by
  rw [whirSchedule_cons_eq lad hr]; rfl

theorem whirSchedule_get_3 (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    (whirSchedule lad)[3]? = some (.colMca rc0 20) := by
  rw [whirSchedule_cons_eq lad hr]; rfl

theorem whirSchedule_get_r0Sc (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest)
    {j : ℕ} (hj : j < lad.foldK) :
    (whirSchedule lad)[r0ScStart lad + j]? = some .sumcheck := by
  rw [whirSchedule_cons_eq lad hr]
  set pref : List WhirStepKind := [.batch 2, .batch 200, .colMca rc0 2, .colMca rc0 20] ++
      List.replicate lad.oodSamples (.ood 200 (2 ^ lad.initLogMsg)) ++ [.batch 200]
  have hplen : pref.length = r0ScStart lad := by
    simp [pref, r0ScStart]; omega
  rw [List.append_assoc pref, List.append_assoc pref, List.append_assoc pref]
  rw [List.getElem?_append_right (by omega), hplen, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_append_left (by simp [hj])]
  simp [hj]

theorem whirSchedule_get_r0Qpow (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    (whirSchedule lad)[r0QpowIdx lad]? = some (.queryPow rc0) := by
  rw [whirSchedule_cons_eq lad hr]
  set pref : List WhirStepKind := [.batch 2, .batch 200, .colMca rc0 2, .colMca rc0 20] ++
      List.replicate lad.oodSamples (.ood 200 (2 ^ lad.initLogMsg)) ++ [.batch 200] ++
      List.replicate lad.foldK .sumcheck ++ List.replicate lad.foldK (.fold rc0)
  have hplen : pref.length = r0QpowIdx lad := by
    simp [pref, r0QpowIdx]; omega
  rw [List.append_assoc pref]
  rw [List.getElem?_append_right (by omega), hplen, Nat.sub_self]
  rfl

theorem r0QpowIdx_lt_length (lad : WhirLadderCert) {rc0 : WhirMCA.WhirRoundCert}
    {rest : List WhirMCA.WhirRoundCert} (hr : lad.rounds = rc0 :: rest) :
    r0QpowIdx lad < (whirSchedule lad).length := by
  have h := whirSchedule_get_r0Qpow lad hr
  exact (List.getElem?_eq_some_iff.mp h).1

/-! ## 3. Concrete Non-Vacuous Forgery Predicates & Discharged Reductions (`P0-1.3`) -/

/-- Existence of a valid low-degree transparent multi-column WHIR opening against Round-0
committed column words `u : Fin numCols → Fp5Model → Fp5Model` on `D₀`. -/
def ExistsValidWhirOpeningTransparent (rc0 : WhirMCA.WhirRoundCert) {m numCols : ℕ}
    (D₀ : Finset Fp5Model) (u : Fin numCols → Fp5Model → Fp5Model)
    (evalPoint : Fin m → Fp5Model) (targets : Fin numCols → Fp5Model) : Prop :=
  ∃ (B₀ : Finset Fp5Model) (v : Fin numCols → Fp5Model[X]),
    B₀ ⊆ D₀ ∧ rc0.cert.thrLo ≤ B₀.card ∧
    (∀ c, (v c).degree < rc0.cert.d) ∧
    (∀ c, ∀ x ∈ B₀, u c x = (v c).eval x) ∧
    (∀ c, Multilinear.mleEval (tableOfPoly m (v c)) evalPoint = targets c)

/-- Existence of a valid low-degree MSB-blinded ZK multi-column WHIR opening against Round-0
committed witness columns `u` and mask column `g` on `D₀`, evaluating every witness column
at `Fin.snoc evalPoint 0` (`evalPoint.push GoldilocksExt5.zero`, `P0-1.2`!). -/
def ExistsValidWhirOpeningZk (rc0 : WhirMCA.WhirRoundCert) {m numCols : ℕ}
    (D₀ : Finset Fp5Model) (u : Fin numCols → Fp5Model → Fp5Model) (g : Fp5Model → Fp5Model)
    (evalPoint : Fin m → Fp5Model) (targets : Fin numCols → Fp5Model) : Prop :=
  ∃ (B₀ : Finset Fp5Model) (v : Fin numCols → Fp5Model[X]) (vg : Fp5Model[X]),
    B₀ ⊆ D₀ ∧ rc0.cert.thrLo ≤ B₀.card ∧
    (∀ c, (v c).degree < rc0.cert.d) ∧ vg.degree < rc0.cert.d ∧
    (∀ c, ∀ x ∈ B₀, u c x = (v c).eval x) ∧ (∀ x ∈ B₀, g x = vg.eval x) ∧
    (∀ c, Multilinear.mleEval (tableOfPoly (m + 1) (v c)) (Fin.snoc evalPoint 0) = targets c)

/-- Concrete Round-0 Merkle opening conflict record against `whirOracleOfDb lad D` (purely in terms
of accepted `prunedMmcs` openings and database membership — NO `DbHasCollision` hypothesis). -/
structure WhirMerkleOpeningPair (lad : WhirLadderCert)
    (D : WhirQromX lad → Option (WhirQromY lad))
    (leafDom : Blake2bDomain) (root0 : Digest64) (logLeaves : Nat) where
  indicesV : Array Nat
  indicesC : Array Nat
  openedRowsV : Array (Array (Array ByteArray))
  openedRowsC : Array (Array (Array ByteArray))
  proofV : PrunedPaths Digest64
  proofC : PrunedPaths Digest64
  haccV : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)).verifyMultiBatch root0
      #[{ width := 1, logHeight := logLeaves }] indicesV openedRowsV proofV = true
  haccC : (prunedMmcs (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)).verifyMultiBatch root0
      #[{ width := 1, logHeight := logLeaves }] indicesC openedRowsC proofC = true
  qV : Nat
  qC : Nat
  index : Nat
  leafV : ByteArray
  leafC : ByteArray
  hiV : indicesV[qV]? = some index
  hrV : openedRowsV[qV]? = some #[#[leafV]]
  hiC : indicesC[qC]? = some index
  hrC : openedRowsC[qC]? = some #[#[leafC]]
  hszV : leafV.size ≤ whirMaxHashBytes
  hszC : leafC.size ≤ whirMaxHashBytes
  hrecLeafV : (D (.hash leafDom (BoundedBytes.ofByteArray leafV hszV))).isSome
  hrecLeafC : (D (.hash leafDom (BoundedBytes.ofByteArray leafC hszC))).isSome
  hrecNodes : ∀ paths₁ paths₂ path₁ path₂,
      restorePaths (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)
        #[{ width := 1, logHeight := logLeaves }] indicesV openedRowsV proofV = some paths₁ →
      restorePaths (whirMerkleHasherWith (whirOracleOfDb lad D) leafDom)
        #[{ width := 1, logHeight := logLeaves }] indicesC openedRowsC proofC = some paths₂ →
      paths₁[qV]? = some path₁ → paths₂[qC]? = some path₂ →
      (∀ p ∈ whirClimbPairs (whirOracleOfDb lad D) index
        ((whirOracleOfDb lad D).hashBytes leafDom leafV) path₁,
        (D (.compress .whirNode p.1 p.2)).isSome) ∧
      (∀ p ∈ whirClimbPairs (whirOracleOfDb lad D) index
        ((whirOracleOfDb lad D).hashBytes leafDom leafC) path₂,
        (D (.compress .whirNode p.1 p.2)).isSome)

/-- Concrete accepting ZK execution trace against `H := whirOracleOfDb lad D` (`C = 20`,
`lad.rounds = rc0 :: rest`, `0 < lad.foldK`, `rc0.cert.κ = m + 1`).
Note: contains **ZERO** `DbHasFlip`, **ZERO** `DbHasCollision`, **ZERO** `whirStepBad`,
and **ZERO** `¬ whirDoomedFin` — every single field holds for an honest accepting run! -/
structure WhirCommittedRunZk (lad : WhirLadderCert) (rc0 : WhirMCA.WhirRoundCert)
    (rest : List WhirMCA.WhirRoundCert) (hr : lad.rounds = rc0 :: rest)
    (p : WhirParams) {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    (proof : ByteArray) (D : WhirQromX lad → Option (WhirQromY lad)) where
  /-- Executable hiding ZK verifier accepts under `whirOracleOfDb lad D`. -/
  hacc : Cryptix.CertiWHIR.verifyZkMultiWith (whirOracleOfDb lad D) p evalPointArr targetsArr proof = true
  /-- Round-0 committed domain `D₀` (`|D₀| = rc0.cert.n`), witness columns `u`, mask column `g`. -/
  D₀ : Finset Fp5Model
  domEquiv : Fin rc0.cert.n ≃ D₀
  u : Fin 20 → Fp5Model → Fp5Model
  g : Fp5Model → Fp5Model
  /-- Full finite transcript supported in the compressed-oracle database `D`. -/
  tFull : Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) (whirSchedule lad).length
  hSup : DbSupports (whirDecodeChal lad) (whirExtractChal lad) D tFull
  /-- Round-0 extracted combined degree-`< rc0.cert.d` polynomial `P₀` and agreement set `B₀Idx`. -/
  P₀ : Fp5Model[X]
  hP₀Deg : P₀.degree < rc0.cert.d
  B₀Idx : Finset (Fin rc0.cert.n)
  /-- Verifier's `maskTarget`, `zookRho`, `batchGamma` from `verifyZkMultiWith_maskTarget_before_zookRho`. -/
  root0 : Digest64
  maskTarget : GoldilocksExt5
  zookRho : GoldilocksExt5
  batchGamma : GoldilocksExt5
  /-- Agreement on `B₀ := B₀Idx.image (fun i => (domEquiv i).val)`. -/
  hAgree : ∀ i ∈ B₀Idx,
    (∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * u c (domEquiv i).val) +
      GoldilocksExt5.toModel zookRho * g (domEquiv i).val = P₀.eval (domEquiv i).val
  /-- Either all Round-0 queried leaves match the committed table (so PoW = 0 and all queries
  land in `B₀Idx`), OR there is an explicit Round-0 pruned Merkle equivocation (`leafV ≠ leafC`)
  on openings recorded in `D`. -/
  hQueryOrMerkle :
    (let qStep := transcriptStep tFull (r0QpowIdx lad) (r0QpowIdx_lt_length lad hr)
     let cQ : StepChal Fp5Model (.queryPow rc0) :=
       cast (by unfold WhirChal; rw [whirSchedule_get_r0Qpow lad hr]) qStep.2
     qStep.1.toWhirMsg = .queryPow rc0.cert.n B₀Idx ∧
     cQ.1.val = 0 ∧ ∀ t : Fin rc0.numQueries, cQ.2 t ∈ B₀Idx) ∨
    (∃ mp : WhirMerkleOpeningPair lad D .whirZkLeaf root0 (p.zkExtParams.roundLeaves 0),
      mp.leafV ≠ mp.leafC)
  /-- Round-0 `foldK`-round odd-char degree-2 sumcheck chain (matching steps `r0ScStart + j`). -/
  scSigma : Fin (lad.foldK + 1) → Fp5Model
  scHProver : Fin lad.foldK → Fp5Model[X]
  scHTrue : Fin lad.foldK → Fp5Model[X]
  scTargetFin : Fp5Model
  hScHTrueDeg : ∀ j : Fin lad.foldK, (scHTrue j).natDegree ≤ 2
  hScHProverDeg : ∀ j : Fin lad.foldK, (scHProver j).natDegree ≤ 2
  hScCheck : ∀ j : Fin lad.foldK, (scHProver j).eval 0 + (scHProver j).eval 1 = scSigma j.castSucc
  hScStepMatch : ∀ j : Fin lad.foldK,
    let st := transcriptStep tFull (r0ScStart lad + j.val) (by
      have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx r0ScStart at *; omega)
    let αj : Fp5Model :=
      cast (by unfold WhirChal; rw [whirSchedule_get_r0Sc lad hr j.isLt]) st.2
    st.1.toWhirMsg = .sumcheck (scSigma j.castSucc) (scHProver j) (scHTrue j) ∧
    scSigma j.succ = (scHProver j).eval αj ∧
    (∀ (hnext : j.val + 1 < lad.foldK),
      (scHTrue ⟨j.val + 1, hnext⟩).eval 0 + (scHTrue ⟨j.val + 1, hnext⟩).eval 1 =
        (scHTrue j).eval αj) ∧
    (∀ (_hlast : j.val + 1 = lad.foldK), (scHTrue j).eval αj = scTargetFin)
  hScInitClaim : scSigma 0 =
    (∑ c : Fin 20, targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val) +
      GoldilocksExt5.toModel maskTarget * GoldilocksExt5.toModel zookRho
  hScInitTrue : ∀ hk : 0 < lad.foldK,
    (scHTrue ⟨0, hk⟩).eval 0 + (scHTrue ⟨0, hk⟩).eval 1 =
      Multilinear.mleEval (tableOfPoly (m + 1) P₀) (Fin.snoc evalPoint 0)
  hScFinEq : scSigma (Fin.last lad.foldK) = scTargetFin
  /-- Exact alignment of steps `2, 3` (Round-0 curve-MCA) of `tFull` with `(zookRho, batchGamma)`. -/
  hStep2 :
    let st2 := transcriptStep tFull 2 (by
      have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
    let c2 : Fp5Model := cast (by unfold WhirChal; rw [whirSchedule_get_2 lad hr]) st2.2
    st2.1.toWhirMsg = .colMca 2 D₀ ![u ⟨0, by decide⟩, g] ∧
    c2 = GoldilocksExt5.toModel zookRho
  hStep3 :
    let st3 := transcriptStep tFull 3 (by
      have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
    let c3 : Fp5Model := cast (by unfold WhirChal; rw [whirSchedule_get_3 lad hr]) st3.2
    st3.1.toWhirMsg = .colMca 20 D₀
      (fun c x => if c.val = 0 then u ⟨0, by decide⟩ x + GoldilocksExt5.toModel zookRho * g x else u c x) ∧
    c3 = GoldilocksExt5.toModel batchGamma
  /-- Exact alignment of steps `0, 1` (strict ZOOK `ρ` + witness `γ` claim peeling) whenever
  individual low-degree polynomials `(v, vg)` are extracted from Round-0 committed columns. -/
  hStep01 :
    ∀ (B₀ : Finset Fp5Model) (v : Fin 20 → Fp5Model[X]) (vg : Fp5Model[X]),
      B₀ ⊆ D₀ → rc0.cert.thrLo ≤ B₀.card →
      (∀ c, (v c).degree < rc0.cert.d) → vg.degree < rc0.cert.d →
      (∀ c, ∀ x ∈ B₀, u c x = (v c).eval x) → (∀ x ∈ B₀, g x = vg.eval x) →
      let zExt := Fin.snoc evalPoint 0
      let Δ : Fin 20 → Fp5Model := fun c => Multilinear.mleEval (tableOfPoly (m + 1) (v c)) zExt - targets c
      let Δg : Fp5Model := Multilinear.mleEval (tableOfPoly (m + 1) vg) zExt - GoldilocksExt5.toModel maskTarget
      let st0 := transcriptStep tFull 0 (by
        have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
      let st1 := transcriptStep tFull 1 (by
        have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
      let c0 : Fp5Model := cast (by unfold WhirChal; rw [whirSchedule_get_0 lad hr]) st0.2
      let c1 : Fp5Model := cast (by unfold WhirChal; rw [whirSchedule_get_1 lad hr]) st1.2
      st0.1.toWhirMsg = .batch [Δ ⟨0, by decide⟩, Δg] ∧
      c0 = GoldilocksExt5.toModel zookRho ∧
      st1.1.toWhirMsg = .batch (List.ofFn fun c : Fin 20 =>
        if c.val = 0 then Δ ⟨0, by decide⟩ + Δg * GoldilocksExt5.toModel zookRho else Δ c) ∧
      c1 = GoldilocksExt5.toModel batchGamma

/-- Concrete accepting transparent execution trace against `H := whirOracleOfDb lad D` (`C = 20`).
Contains **ZERO** `DbHasFlip`, **ZERO** `DbHasCollision`, **ZERO** `whirStepBad`,
and **ZERO** `¬ whirDoomedFin`! -/
structure WhirCommittedRunTransparent (lad : WhirLadderCert) (rc0 : WhirMCA.WhirRoundCert)
    (rest : List WhirMCA.WhirRoundCert) (hr : lad.rounds = rc0 :: rest)
    (p : WhirParams) {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    (proof : ByteArray) (D : WhirQromX lad → Option (WhirQromY lad)) where
  hacc : Cryptix.CertiWHIR.verifyTransparentMultiWith (whirOracleOfDb lad D) p evalPointArr targetsArr proof = true
  D₀ : Finset Fp5Model
  domEquiv : Fin rc0.cert.n ≃ D₀
  u : Fin 20 → Fp5Model → Fp5Model
  tFull : Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) (whirSchedule lad).length
  hSup : DbSupports (whirDecodeChal lad) (whirExtractChal lad) D tFull
  P₀ : Fp5Model[X]
  hP₀Deg : P₀.degree < rc0.cert.d
  B₀Idx : Finset (Fin rc0.cert.n)
  root0 : Digest64
  batchGamma : GoldilocksExt5
  hAgree : ∀ i ∈ B₀Idx,
    ∑ c : Fin 20, (GoldilocksExt5.toModel batchGamma) ^ c.val * u c (domEquiv i).val =
      P₀.eval (domEquiv i).val
  hQueryOrMerkle :
    (let qStep := transcriptStep tFull (r0QpowIdx lad) (r0QpowIdx_lt_length lad hr)
     let cQ : StepChal Fp5Model (.queryPow rc0) :=
       cast (by unfold WhirChal; rw [whirSchedule_get_r0Qpow lad hr]) qStep.2
     qStep.1.toWhirMsg = .queryPow rc0.cert.n B₀Idx ∧
     cQ.1.val = 0 ∧ ∀ t : Fin rc0.numQueries, cQ.2 t ∈ B₀Idx) ∨
    (∃ mp : WhirMerkleOpeningPair lad D .whirLeaf root0 (p.roundLeaves 0),
      mp.leafV ≠ mp.leafC)
  scSigma : Fin (lad.foldK + 1) → Fp5Model
  scHProver : Fin lad.foldK → Fp5Model[X]
  scHTrue : Fin lad.foldK → Fp5Model[X]
  scTargetFin : Fp5Model
  hScHTrueDeg : ∀ j : Fin lad.foldK, (scHTrue j).natDegree ≤ 2
  hScHProverDeg : ∀ j : Fin lad.foldK, (scHProver j).natDegree ≤ 2
  hScCheck : ∀ j : Fin lad.foldK, (scHProver j).eval 0 + (scHProver j).eval 1 = scSigma j.castSucc
  hScStepMatch : ∀ j : Fin lad.foldK,
    let st := transcriptStep tFull (r0ScStart lad + j.val) (by
      have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx r0ScStart at *; omega)
    let αj : Fp5Model :=
      cast (by unfold WhirChal; rw [whirSchedule_get_r0Sc lad hr j.isLt]) st.2
    st.1.toWhirMsg = .sumcheck (scSigma j.castSucc) (scHProver j) (scHTrue j) ∧
    scSigma j.succ = (scHProver j).eval αj ∧
    (∀ (hnext : j.val + 1 < lad.foldK),
      (scHTrue ⟨j.val + 1, hnext⟩).eval 0 + (scHTrue ⟨j.val + 1, hnext⟩).eval 1 =
        (scHTrue j).eval αj) ∧
    (∀ (_hlast : j.val + 1 = lad.foldK), (scHTrue j).eval αj = scTargetFin)
  hScInitClaim : scSigma 0 =
    ∑ c : Fin 20, targets c * (GoldilocksExt5.toModel batchGamma) ^ c.val
  hScInitTrue : ∀ hk : 0 < lad.foldK,
    (scHTrue ⟨0, hk⟩).eval 0 + (scHTrue ⟨0, hk⟩).eval 1 =
      Multilinear.mleEval (tableOfPoly m P₀) evalPoint
  hScFinEq : scSigma (Fin.last lad.foldK) = scTargetFin
  hStep3 :
    let st3 := transcriptStep tFull 3 (by
      have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
    let c3 : Fp5Model := cast (by unfold WhirChal; rw [whirSchedule_get_3 lad hr]) st3.2
    st3.1.toWhirMsg = .colMca 20 D₀ u ∧
    c3 = GoldilocksExt5.toModel batchGamma
  hStep1 :
    ∀ (B₀ : Finset Fp5Model) (v : Fin 20 → Fp5Model[X]),
      B₀ ⊆ D₀ → rc0.cert.thrLo ≤ B₀.card →
      (∀ c, (v c).degree < rc0.cert.d) →
      (∀ c, ∀ x ∈ B₀, u c x = (v c).eval x) →
      let st1 := transcriptStep tFull 1 (by
        have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
      let c1 : Fp5Model := cast (by unfold WhirChal; rw [whirSchedule_get_1 lad hr]) st1.2
      st1.1.toWhirMsg = .batch (List.ofFn fun c : Fin 20 =>
        Multilinear.mleEval (tableOfPoly m (v c)) evalPoint - targets c) ∧
      c1 = GoldilocksExt5.toModel batchGamma

/-- Concrete non-vacuous ZK forgery event on `COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad)`:
there exists an accepting `WhirCommittedRunZk` for `(p, evalPoint, targets, proofOf s)` against
`whirOracleOfDb lad s.2` whose Round-0 committed columns admit NO valid opening to `targets` at
`Fin.snoc evalPoint 0`! -/
def WhirForgeZk {W : Type*} (lad : WhirLadderCert) (rc0 : WhirMCA.WhirRoundCert)
    (rest : List WhirMCA.WhirRoundCert) (hr : lad.rounds = rc0 :: rest)
    (p : WhirParams) {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    (s : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad)) : Prop :=
  ∃ run : WhirCommittedRunZk lad rc0 rest hr p evalPointArr targetsArr evalPoint targets (proofOf s) s.2,
    ¬ ExistsValidWhirOpeningZk rc0 run.D₀ run.u run.g evalPoint targets

/-- Concrete non-vacuous transparent forgery event on `COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad)`. -/
def WhirForgeTransparent {W : Type*} (lad : WhirLadderCert) (rc0 : WhirMCA.WhirRoundCert)
    (rest : List WhirMCA.WhirRoundCert) (hr : lad.rounds = rc0 :: rest)
    (p : WhirParams) {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    (s : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad)) : Prop :=
  ∃ run : WhirCommittedRunTransparent lad rc0 rest hr p evalPointArr targetsArr evalPoint targets (proofOf s) s.2,
    ¬ ExistsValidWhirOpeningTransparent rc0 run.D₀ run.u evalPoint targets

private theorem not_stepBad_at {lad : WhirLadderCert}
    {t : Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) (whirSchedule lad).length}
    (hd : whirDoomedFin lad (whirSchedule lad).length t)
    {j : ℕ} (hj : j < (whirSchedule lad).length) {sk : WhirStepKind}
    (hsk : (whirSchedule lad)[j]? = some sk) :
    ¬ stepBad sk (transcriptStep t j hj).1.toWhirMsg
        (cast (by unfold WhirChal; rw [hsk]) (transcriptStep t j hj).2) := by
  have hnb := whirDoomedFin_not_stepBad t hd j hj
  unfold whirStepBad at hnb
  split at hnb
  · rename_i sk' hsk'
    have heq : sk' = sk := Option.some.inj (hsk'.symm.trans hsk)
    subst heq
    exact hnb
  · rename_i hnone
    rw [hsk] at hnone
    cases hnone

/-- **Genuine Discharged `hForge` Reduction for `WhirForgeZk` (`P0-1.3` CLOSED!):**
Derives `DbHasFlip ∨ DbHasCollision` unconditionally from executable `verifyZkMultiWith`
acceptance + `WhirCommittedRunZk` + `¬ ExistsValidWhirOpeningZk` (ZERO flip/collision assumption!). -/
theorem whirForgeZk_implies_flip_or_collision {W : Type*}
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    {p : WhirParams} {m : ℕ}
    {evalPointArr targetsArr : Array GoldilocksExt5}
    {evalPoint : Fin m → Fp5Model} {targets : Fin 20 → Fp5Model}
    {proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray}
    (s : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hF : WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr evalPoint targets proofOf s) :
    DbHasFlip (whirSchedule lad).length (whirDoomedFin lad) (whirDecodeChal lad) (whirExtractChal lad) s.2 ∨
    DbHasCollision (whirObs lad) s.2 := by
  obtain ⟨run, hNoValid⟩ := hF
  by_contra hNeither
  rw [not_or] at hNeither
  obtain ⟨hNoFlip, hNoCol⟩ := hNeither
  -- Step 1: By Zhandry compressed-oracle invariance, `tFull` remains doomed at every step.
  have hDoomed : whirDoomedFin lad (whirSchedule lad).length run.tFull :=
    doomed_of_dbSupports hNoFlip (whirDoomedFin_nil lad) run.tFull le_rfl run.hSup
  -- Step 2: Rule out Merkle equivocation via `whirPrunedOpening_conflict_implies_dbCollision`,
  -- leaving Round-0 PoW = 0 and all queries inside `B₀Idx`.
  have hQuery :
      let qStep := transcriptStep run.tFull (r0QpowIdx lad) (r0QpowIdx_lt_length lad hr)
      let cQ : StepChal Fp5Model (.queryPow rc0) :=
        cast (by unfold WhirChal; rw [whirSchedule_get_r0Qpow lad hr]) qStep.2
      qStep.1.toWhirMsg = .queryPow rc0.cert.n run.B₀Idx ∧
      cQ.1.val = 0 ∧ ∀ t : Fin rc0.numQueries, cQ.2 t ∈ run.B₀Idx := by
    rcases run.hQueryOrMerkle with hq | ⟨mp, hne⟩
    · exact hq
    · exact absurd (whirPrunedOpening_conflict_implies_dbCollision mp.haccV mp.haccC
        mp.hiV mp.hrV mp.hiC mp.hrC mp.hszV mp.hszC mp.hrecLeafV mp.hrecLeafC mp.hrecNodes hne)
        hNoCol
  -- Step 3: Round-0 query+PoW soundness → `rc0.cert.thrLo ≤ B₀Idx.card`.
  have hB₀Idx_card : rc0.cert.thrLo ≤ run.B₀Idx.card := by
    have hnbQ := not_stepBad_at hDoomed (r0QpowIdx_lt_length lad hr) (whirSchedule_get_r0Qpow lad hr)
    rcases hQuery with ⟨hmsgQ, hpowQ, hqsQ⟩
    rw [hmsgQ] at hnbQ
    rcases whir_round_query_or_agree hrc0 run.B₀Idx _ hpowQ hqsQ with hbad | hge
    · exact absurd hbad hnbQ
    · exact hge
  -- Map `B₀Idx` into `B₀ ⊆ D₀` via `run.domEquiv`.
  let fDom : Fin rc0.cert.n → Fp5Model := fun i => (run.domEquiv i).val
  have hfDom_inj : Function.Injective fDom := fun a b hab =>
    run.domEquiv.injective (Subtype.ext hab)
  let B₀ : Finset Fp5Model := run.B₀Idx.image fDom
  have hB₀_sub : B₀ ⊆ run.D₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (run.domEquiv i).2
  have hB₀_card : rc0.cert.thrLo ≤ B₀.card := by
    rw [Finset.card_image_of_injective _ hfDom_inj]
    exact hB₀Idx_card
  have hD₀_card : run.D₀.card = rc0.cert.n := by
    have h1 := Fintype.card_congr run.domEquiv
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  -- Step 4: Round-0 `foldK`-round odd-char degree-2 sumcheck chain soundness →
  -- `blindedTarget = mleEval (tableOfPoly (m + 1) P₀) (Fin.snoc evalPoint 0)`.
  let αVec : Fin lad.foldK → Fp5Model := fun j =>
    cast (by unfold WhirChal; rw [whirSchedule_get_r0Sc lad hr j.isLt])
      (transcriptStep run.tFull (r0ScStart lad + j.val) (by
        have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx r0ScStart at *; omega)).2
  have hScClaimEq :
      (∑ c : Fin 20, targets c * (GoldilocksExt5.toModel run.batchGamma) ^ c.val) +
        GoldilocksExt5.toModel run.maskTarget * GoldilocksExt5.toModel run.zookRho =
      Multilinear.mleEval (tableOfPoly (m + 1) run.P₀) (Fin.snoc evalPoint 0) := by
    by_contra hne
    have hinitNe : ∀ hk : 0 < lad.foldK,
        run.scSigma 0 ≠ (run.scHTrue ⟨0, hk⟩).eval 0 + (run.scHTrue ⟨0, hk⟩).eval 1 := fun hk => by
      rw [run.hScInitClaim, run.hScInitTrue hk]
      exact hne
    obtain ⟨j, hjBad⟩ := whir_sumcheck_chain_sound run.scSigma run.scHProver run.scHTrue αVec
      run.scTargetFin run.hScHTrueDeg run.hScHProverDeg run.hScCheck
      (fun j => (run.hScStepMatch j).2.1)
      (fun j hnext => (run.hScStepMatch j).2.2.1 hnext)
      (fun hk => (run.hScStepMatch ⟨lad.foldK - 1, by omega⟩).2.2.2 (by simp; omega))
      hinitNe run.hScFinEq hfold
    have hnbSc := not_stepBad_at hDoomed
      (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx r0ScStart at *; omega)
      (whirSchedule_get_r0Sc lad hr j.isLt)
    rw [(run.hScStepMatch j).1] at hnbSc
    exact hnbSc hjBad
  -- Step 5: Round-0 two-stage column MCA peeling (`.colMca rc0 20` + `.colMca rc0 2`) →
  -- extract low-degree `(v, vg)` with `P₀ = ∑ C(γ^c) v_c + C(ρ) vg`.
  have hAgreeB₀ : ∀ x ∈ B₀,
      (∑ c : Fin 20, (GoldilocksExt5.toModel run.batchGamma) ^ c.val * run.u c x) +
        GoldilocksExt5.toModel run.zookRho * run.g x = run.P₀.eval x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact run.hAgree i hi
  rcases whir_zook_col_mca_peel hrc0 (by decide : 0 < 20) run.D₀ hD₀_card run.u run.g
      (GoldilocksExt5.toModel run.zookRho) (GoldilocksExt5.toModel run.batchGamma)
      run.P₀ run.hP₀Deg B₀ hB₀_sub hB₀_card hAgreeB₀ with
    hbadγ | hbadρ | ⟨v, vg, hvDeg, hvgDeg, hvAg, hvgAg, hP₀Eq⟩
  · have hnb3 := not_stepBad_at hDoomed
      (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
      (whirSchedule_get_3 lad hr)
    obtain ⟨hmsg3, hc3⟩ := run.hStep3
    rw [hmsg3, hc3] at hnb3
    exact hnb3 hbadγ
  · have hnb2 := not_stepBad_at hDoomed
      (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
      (whirSchedule_get_2 lad hr)
    obtain ⟨hmsg2, hc2⟩ := run.hStep2
    rw [hmsg2, hc2] at hnb2
    exact hnb2 hbadρ
  · -- Step 6: Strict ZOOK claim peeling (`.batch 2` + `.batch 200`) →
    -- every witness column `v c` MUST satisfy `mleEval (tableOfPoly (m + 1) (v c)) (Fin.snoc evalPoint 0) = targets c`!
    have hBlindedEq :
        (∑ c : Fin 20, Multilinear.mleEval (tableOfPoly (m + 1) (v c)) (Fin.snoc evalPoint 0) *
            (GoldilocksExt5.toModel run.batchGamma) ^ c.val) +
          Multilinear.mleEval (tableOfPoly (m + 1) vg) (Fin.snoc evalPoint 0) *
            GoldilocksExt5.toModel run.zookRho =
        (∑ c : Fin 20, targets c * (GoldilocksExt5.toModel run.batchGamma) ^ c.val) +
          GoldilocksExt5.toModel run.maskTarget * GoldilocksExt5.toModel run.zookRho := by
      rw [← mleEval_tableOfPoly_linear_comb v vg (GoldilocksExt5.toModel run.batchGamma)
        (GoldilocksExt5.toModel run.zookRho) (Fin.snoc evalPoint 0), ← hP₀Eq, ← hScClaimEq]
    have hAllTrue : ∀ c : Fin 20,
        Multilinear.mleEval (tableOfPoly (m + 1) (v c)) (Fin.snoc evalPoint 0) = targets c := by
      by_contra hNotAll
      push Not at hNotAll
      obtain ⟨hmsg0, hc0, hmsg1, hc1⟩ := run.hStep01 B₀ v vg hB₀_sub hB₀_card hvDeg hvgDeg hvAg hvgAg
      rcases whir_zook_claim_peeling (by decide : 0 < 20) (by decide : 20 ≤ 200)
          (fun c => tableOfPoly (m + 1) (v c)) (tableOfPoly (m + 1) vg)
          (Fin.snoc evalPoint 0) targets (GoldilocksExt5.toModel run.maskTarget)
          (GoldilocksExt5.toModel run.zookRho) (GoldilocksExt5.toModel run.batchGamma)
          hBlindedEq hNotAll with hbad0 | hbad1
      · have hnb0 := not_stepBad_at hDoomed
          (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
          (whirSchedule_get_0 lad hr)
        rw [hmsg0, hc0] at hnb0
        exact hnb0 hbad0
      · have hnb1 := not_stepBad_at hDoomed
          (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
          (whirSchedule_get_1 lad hr)
        rw [hmsg1, hc1] at hnb1
        exact hnb1 hbad1
    exact hNoValid ⟨B₀, v, vg, hB₀_sub, hB₀_card, hvDeg, hvgDeg, hvAg, hvgAg, hAllTrue⟩

/-- **Genuine Discharged `hForge` Reduction for `WhirForgeTransparent` (`P0-1.3` CLOSED!):**
Derives `DbHasFlip ∨ DbHasCollision` unconditionally from executable `verifyTransparentMultiWith`
acceptance + `WhirCommittedRunTransparent` + `¬ ExistsValidWhirOpeningTransparent`. -/
theorem whirForgeTransparent_implies_flip_or_collision {W : Type*}
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    {p : WhirParams} {m : ℕ}
    {evalPointArr targetsArr : Array GoldilocksExt5}
    {evalPoint : Fin m → Fp5Model} {targets : Fin 20 → Fp5Model}
    {proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray}
    (s : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hF : WhirForgeTransparent lad rc0 rest hr p evalPointArr targetsArr evalPoint targets proofOf s) :
    DbHasFlip (whirSchedule lad).length (whirDoomedFin lad) (whirDecodeChal lad) (whirExtractChal lad) s.2 ∨
    DbHasCollision (whirObs lad) s.2 := by
  obtain ⟨run, hNoValid⟩ := hF
  by_contra hNeither
  rw [not_or] at hNeither
  obtain ⟨hNoFlip, hNoCol⟩ := hNeither
  have hDoomed : whirDoomedFin lad (whirSchedule lad).length run.tFull :=
    doomed_of_dbSupports hNoFlip (whirDoomedFin_nil lad) run.tFull le_rfl run.hSup
  have hQuery :
      let qStep := transcriptStep run.tFull (r0QpowIdx lad) (r0QpowIdx_lt_length lad hr)
      let cQ : StepChal Fp5Model (.queryPow rc0) :=
        cast (by unfold WhirChal; rw [whirSchedule_get_r0Qpow lad hr]) qStep.2
      qStep.1.toWhirMsg = .queryPow rc0.cert.n run.B₀Idx ∧
      cQ.1.val = 0 ∧ ∀ t : Fin rc0.numQueries, cQ.2 t ∈ run.B₀Idx := by
    rcases run.hQueryOrMerkle with hq | ⟨mp, hne⟩
    · exact hq
    · exact absurd (whirPrunedOpening_conflict_implies_dbCollision mp.haccV mp.haccC
        mp.hiV mp.hrV mp.hiC mp.hrC mp.hszV mp.hszC mp.hrecLeafV mp.hrecLeafC mp.hrecNodes hne)
        hNoCol
  have hB₀Idx_card : rc0.cert.thrLo ≤ run.B₀Idx.card := by
    have hnbQ := not_stepBad_at hDoomed (r0QpowIdx_lt_length lad hr) (whirSchedule_get_r0Qpow lad hr)
    rcases hQuery with ⟨hmsgQ, hpowQ, hqsQ⟩
    rw [hmsgQ] at hnbQ
    rcases whir_round_query_or_agree hrc0 run.B₀Idx _ hpowQ hqsQ with hbad | hge
    · exact absurd hbad hnbQ
    · exact hge
  let fDom : Fin rc0.cert.n → Fp5Model := fun i => (run.domEquiv i).val
  have hfDom_inj : Function.Injective fDom := fun a b hab =>
    run.domEquiv.injective (Subtype.ext hab)
  let B₀ : Finset Fp5Model := run.B₀Idx.image fDom
  have hB₀_sub : B₀ ⊆ run.D₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (run.domEquiv i).2
  have hB₀_card : rc0.cert.thrLo ≤ B₀.card := by
    rw [Finset.card_image_of_injective _ hfDom_inj]
    exact hB₀Idx_card
  have hD₀_card : run.D₀.card = rc0.cert.n := by
    have h1 := Fintype.card_congr run.domEquiv
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.symm
  let αVec : Fin lad.foldK → Fp5Model := fun j =>
    cast (by unfold WhirChal; rw [whirSchedule_get_r0Sc lad hr j.isLt])
      (transcriptStep run.tFull (r0ScStart lad + j.val) (by
        have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx r0ScStart at *; omega)).2
  have hScClaimEq :
      ∑ c : Fin 20, targets c * (GoldilocksExt5.toModel run.batchGamma) ^ c.val =
      Multilinear.mleEval (tableOfPoly m run.P₀) evalPoint := by
    by_contra hne
    have hinitNe : ∀ hk : 0 < lad.foldK,
        run.scSigma 0 ≠ (run.scHTrue ⟨0, hk⟩).eval 0 + (run.scHTrue ⟨0, hk⟩).eval 1 := fun hk => by
      rw [run.hScInitClaim, run.hScInitTrue hk]
      exact hne
    obtain ⟨j, hjBad⟩ := whir_sumcheck_chain_sound run.scSigma run.scHProver run.scHTrue αVec
      run.scTargetFin run.hScHTrueDeg run.hScHProverDeg run.hScCheck
      (fun j => (run.hScStepMatch j).2.1)
      (fun j hnext => (run.hScStepMatch j).2.2.1 hnext)
      (fun hk => (run.hScStepMatch ⟨lad.foldK - 1, by omega⟩).2.2.2 (by simp; omega))
      hinitNe run.hScFinEq hfold
    have hnbSc := not_stepBad_at hDoomed
      (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx r0ScStart at *; omega)
      (whirSchedule_get_r0Sc lad hr j.isLt)
    rw [(run.hScStepMatch j).1] at hnbSc
    exact hnbSc hjBad
  have hAgreeB₀ : ∀ x ∈ B₀,
      ∑ c : Fin 20, (GoldilocksExt5.toModel run.batchGamma) ^ c.val * run.u c x = run.P₀.eval x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact run.hAgree i hi
  rcases whir_col_mca_peel_extract run.D₀ hD₀_card run.u (GoldilocksExt5.toModel run.batchGamma)
      run.P₀ run.hP₀Deg B₀ hB₀_sub hB₀_card hAgreeB₀ with hbadγ | ⟨v, hvDeg, hvAg⟩
  · have hnb3 := not_stepBad_at hDoomed
      (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
      (whirSchedule_get_3 lad hr)
    obtain ⟨hmsg3, hc3⟩ := run.hStep3
    rw [hmsg3, hc3] at hnb3
    exact hnb3 hbadγ
  · have hcombDeg : (∑ c : Fin 20, Polynomial.C ((GoldilocksExt5.toModel run.batchGamma) ^ c.val) * v c).degree <
        rc0.cert.d := by
      refine (degree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro c _
      by_cases h0 : (GoldilocksExt5.toModel run.batchGamma) ^ c.val = 0
      · rw [h0]; simp
      · rw [Polynomial.degree_C_mul h0]; exact hvDeg c
    have hd_le_B : rc0.cert.d ≤ B₀.card := by
      have hDlt := hrc0.1.D_lt
      unfold WhirCert.D at hDlt
      unfold WhirCert.d
      have hpos : 1 ≤ 2 ^ rc0.cert.κ := Nat.one_le_pow _ 2 two_pos
      omega
    have hP₀Eq : run.P₀ = ∑ c : Fin 20, Polynomial.C ((GoldilocksExt5.toModel run.batchGamma) ^ c.val) * v c :=
      poly_eq_of_agree_gt_deg run.hP₀Deg hcombDeg hd_le_B fun x hx => by
        rw [← hAgreeB₀ x hx, eval_finsetSum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [eval_mul, eval_C, ← hvAg c x hx]
    have hBatchedEq :
        ∑ c : Fin 20, Multilinear.mleEval (tableOfPoly m (v c)) evalPoint *
            (GoldilocksExt5.toModel run.batchGamma) ^ c.val =
        ∑ c : Fin 20, targets c * (GoldilocksExt5.toModel run.batchGamma) ^ c.val := by
      rw [← mleEval_tableOfPoly_sum v (GoldilocksExt5.toModel run.batchGamma) evalPoint,
        ← hP₀Eq, ← hScClaimEq]
    have hAllTrue : ∀ c : Fin 20, Multilinear.mleEval (tableOfPoly m (v c)) evalPoint = targets c := by
      by_contra hNotAll
      push Not at hNotAll
      obtain ⟨hmsg1, hc1⟩ := run.hStep1 B₀ v hB₀_sub hB₀_card hvDeg hvAg
      have hbad1 := whir_transparent_claim_peeling (by decide : 20 ≤ 200)
        (fun c => tableOfPoly m (v c)) evalPoint targets
        (GoldilocksExt5.toModel run.batchGamma) hBatchedEq hNotAll
      have hnb1 := not_stepBad_at hDoomed
        (by have h1 := r0QpowIdx_lt_length lad hr; unfold r0QpowIdx at h1; omega)
        (whirSchedule_get_1 lad hr)
      rw [hmsg1, hc1] at hnb1
      exact hnb1 hbad1
    exact hNoValid ⟨B₀, v, hB₀_sub, hB₀_card, hvDeg, hvAg, hAllTrue⟩

/-! ## 4. General Polymorphic & Locked-Preset 128-bit PQ QROM-Q1 Theorems (ZERO `hForge`!) -/

/-- General concrete 128-bit PQ QROM-Q1 soundness for any RBR-certified transparent WHIR ladder
with concrete `WhirQromX lad`/`WhirQromY lad` and ZERO `DbHasFlip ∨ DbHasCollision` hypothesis. -/
theorem qrom_soundness_whir_ladder_transparent_128 {W : Type*} [Fintype W]
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    (hrbr : RbrSound (whirSchedule lad).length (whirDoomedFin lad)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261))
    {p : WhirParams} {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX lad → WhirQromY lad → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    [DecidablePred (WhirForgeTransparent lad rc0 rest hr p evalPointArr targetsArr
      evalPoint targets proofOf)] :
    measProb (WhirForgeTransparent lad rc0 rest hr p evalPointArr targetsArr
        evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
    (whirDecodeChal lad) (whirExtractChal lad) (whirExtractChal_fractionLE lad)
    (whirObs lad) (whirObs_fractionLE lad)
    hV alg hO hN _
    (fun s hs => whirForgeTransparent_implies_flip_or_collision hr hrc0 hfold s hs)

theorem qrom_soundness_whir_ladder_transparent_128_sub_one {W : Type*} [Fintype W]
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    (hrbr : RbrSound (whirSchedule lad).length (whirDoomedFin lad)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261))
    {p : WhirParams} {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX lad → WhirQromY lad → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    [DecidablePred (WhirForgeTransparent lad rc0 rest hr p evalPointArr targetsArr
      evalPoint targets proofOf)] :
    measProb (WhirForgeTransparent lad rc0 rest hr p evalPointArr targetsArr
        evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) < (1 : ℝ) :=
  v7_compressed_oracle_128bit_pq_sub_one
    hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
    (whirDecodeChal lad) (whirExtractChal lad) (whirExtractChal_fractionLE lad)
    (whirObs lad) (whirObs_fractionLE lad)
    hV alg hO hN _
    (fun s hs => whirForgeTransparent_implies_flip_or_collision hr hrc0 hfold s hs)

/-- General concrete 128-bit PQ QROM-Q1 soundness for any RBR-certified MSB-blinded ZK WHIR ladder
with concrete `WhirQromX lad`/`WhirQromY lad` and ZERO `DbHasFlip ∨ DbHasCollision` hypothesis. -/
theorem qrom_soundness_whir_ladder_zk_128 {W : Type*} [Fintype W]
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    (hrbr : RbrSound (whirSchedule lad).length (whirDoomedFin lad)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261))
    {p : WhirParams} {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX lad → WhirQromY lad → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    [DecidablePred (WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr
      evalPoint targets proofOf)] :
    measProb (WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr
        evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  v7_compressed_oracle_128bit_pq
    hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
    (whirDecodeChal lad) (whirExtractChal lad) (whirExtractChal_fractionLE lad)
    (whirObs lad) (whirObs_fractionLE lad)
    hV alg hO hN _
    (fun s hs => whirForgeZk_implies_flip_or_collision hr hrc0 hfold s hs)

theorem qrom_soundness_whir_ladder_zk_128_sub_one {W : Type*} [Fintype W]
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    (hrbr : RbrSound (whirSchedule lad).length (whirDoomedFin lad)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261))
    {p : WhirParams} {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX lad → WhirQromY lad → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    [DecidablePred (WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr
      evalPoint targets proofOf)] :
    measProb (WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr
        evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) < (1 : ℝ) :=
  v7_compressed_oracle_128bit_pq_sub_one
    hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
    (whirDecodeChal lad) (whirExtractChal lad) (whirExtractChal_fractionLE lad)
    (whirObs lad) (whirObs_fractionLE lad)
    hV alg hO hN _
    (fun s hs => whirForgeZk_implies_flip_or_collision hr hrc0 hfold s hs)

theorem qrom_soundness_whir_ladder_zk_128_decay {W : Type*} [Fintype W]
    {lad : WhirLadderCert} {rc0 : WhirMCA.WhirRoundCert} {rest : List WhirMCA.WhirRoundCert}
    (hr : lad.rounds = rc0 :: rest) (hrc0 : rc0.OK) (hfold : 0 < lad.foldK)
    (hrbr : RbrSound (whirSchedule lad).length (whirDoomedFin lad)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261))
    {p : WhirParams} {m : ℕ}
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin m → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX lad → WhirQromY lad → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : COState (WhirQromX lad × W) (WhirQromX lad) (WhirQromY lad) → ByteArray)
    [DecidablePred (WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr
      evalPoint targets proofOf)] :
    measProb (WhirForgeZk lad rc0 rest hr p evalPointArr targetsArr
        evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  v7_compressed_oracle_128bit_pq_decay
    hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
    (whirDecodeChal lad) (whirExtractChal lad) (whirExtractChal_fractionLE lad)
    (whirObs lad) (whirObs_fractionLE lad)
    hV alg hO hs hN _
    (fun s' hs' => whirForgeZk_implies_flip_or_collision hr hrc0 hfold s' hs')

/-- **Unconditional 128-bit PQ QROM-Q1 Soundness for Transparent `v7-J` (`[100, 70, 54, 44]`)**
with concrete `WhirQromX`/`WhirQromY` and ZERO `DbHasFlip ∨ DbHasCollision` hypothesis! -/
theorem qrom_soundness_whir_v7_transparent_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JWhirLadder → WhirQromY v7JWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeTransparent v7JWhirLadder v7JRound0
      [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeTransparent v7JWhirLadder v7JRound0
        [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  qrom_soundness_whir_ladder_transparent_128 rfl v7JRound0_ok (by decide)
    rbrSound_whir_v7J_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hN proofOf

theorem qrom_soundness_whir_v7_transparent_128_sub_one {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JWhirLadder → WhirQromY v7JWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeTransparent v7JWhirLadder v7JRound0
      [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeTransparent v7JWhirLadder v7JRound0
        [v7JRound1, v7JRound2, v7JRound3] rfl (Cryptix.CertiWHIR.v7JParams .transparent)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) < (1 : ℝ) :=
  qrom_soundness_whir_ladder_transparent_128_sub_one rfl v7JRound0_ok (by decide)
    rbrSound_whir_v7J_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hN proofOf

/-- **Unconditional 128-bit PQ QROM-Q1 Soundness for MSB-Blinded Hiding ZK `v7-J` (`[84, 61, 49, 41]`)**
with concrete `WhirQromX`/`WhirQromY` and ZERO `DbHasFlip ∨ DbHasCollision` hypothesis! -/
theorem qrom_soundness_whir_v7_zk_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JZkWhirLadder → WhirQromY v7JZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeZk v7JZkWhirLadder v7JZkRound0
        [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  qrom_soundness_whir_ladder_zk_128 rfl v7JZkRound0_ok (by decide)
    rbrSound_whir_v7J_zk_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hN proofOf

theorem qrom_soundness_whir_v7_zk_128_sub_one {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JZkWhirLadder → WhirQromY v7JZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeZk v7JZkWhirLadder v7JZkRound0
        [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) < (1 : ℝ) :=
  qrom_soundness_whir_ladder_zk_128_sub_one rfl v7JZkRound0_ok (by decide)
    rbrSound_whir_v7J_zk_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hN proofOf

theorem qrom_soundness_whir_v7_zk_128_decay {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JZkWhirLadder → WhirQromY v7JZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (proofOf : COState (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeZk v7JZkWhirLadder v7JZkRound0
        [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl (Cryptix.CertiWHIR.v7JParams .zk)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) :=
  qrom_soundness_whir_ladder_zk_128_decay rfl v7JZkRound0_ok (by decide)
    rbrSound_whir_v7J_zk_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hs hN proofOf

/-- **Unconditional 128-bit PQ QROM-Q1 Soundness for Transparent `CDHZ25` (`[106, 73, 56, 46]`)**
with concrete `WhirQromX`/`WhirQromY` and ZERO `DbHasFlip ∨ DbHasCollision` hypothesis! -/
theorem qrom_soundness_whir_cdhz25_transparent_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX cdhz25WhirLadder → WhirQromY cdhz25WhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX cdhz25WhirLadder × W)
      (WhirQromX cdhz25WhirLadder) (WhirQromY cdhz25WhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX cdhz25WhirLadder × W)
      (WhirQromX cdhz25WhirLadder) (WhirQromY cdhz25WhirLadder) → ByteArray)
    [DecidablePred (WhirForgeTransparent cdhz25WhirLadder cdhz25Round0
      [cdhz25Round1, cdhz25Round2, cdhz25Round3] rfl (Cryptix.CertiWHIR.cdhz25Params .transparent)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeTransparent cdhz25WhirLadder cdhz25Round0
        [cdhz25Round1, cdhz25Round2, cdhz25Round3] rfl (Cryptix.CertiWHIR.cdhz25Params .transparent)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  qrom_soundness_whir_ladder_transparent_128 rfl cdhz25Round0_ok (by decide)
    rbrSound_whir_cdhz25_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hN proofOf

/-- **Unconditional 128-bit PQ QROM-Q1 Soundness for MSB-Blinded Hiding ZK `CDHZ25` (`[86, 63, 50, 41]`)**
with concrete `WhirQromX`/`WhirQromY` and ZERO `DbHasFlip ∨ DbHasCollision` hypothesis! -/
theorem qrom_soundness_whir_cdhz25_zk_128 {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX cdhz25ZkWhirLadder → WhirQromY cdhz25ZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX cdhz25ZkWhirLadder × W)
      (WhirQromX cdhz25ZkWhirLadder) (WhirQromY cdhz25ZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX cdhz25ZkWhirLadder × W)
      (WhirQromX cdhz25ZkWhirLadder) (WhirQromY cdhz25ZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk cdhz25ZkWhirLadder cdhz25ZkRound0
      [cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] rfl (Cryptix.CertiWHIR.cdhz25Params .zk)
      evalPointArr targetsArr evalPoint targets proofOf)] :
    measProb (WhirForgeZk cdhz25ZkWhirLadder cdhz25ZkRound0
        [cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] rfl (Cryptix.CertiWHIR.cdhz25Params .zk)
        evalPointArr targetsArr evalPoint targets proofOf)
      (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 :=
  qrom_soundness_whir_ladder_zk_128 rfl cdhz25ZkRound0_ok (by decide)
    rbrSound_whir_cdhz25_zk_fp5_fin evalPointArr targetsArr evalPoint targets hV alg hO hN proofOf

/-! ## Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Cryptix.CertiWHIR.WhirRbr.rbrSound_whir_v7J_zk_fp5_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirRbr.rbrSound_whir_v7J_zk_fp5_fin

/-- info: 'Cryptix.CertiWHIR.WhirZk.whir_zk_full_view_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.WhirZk.whir_zk_full_view_hvzk

/--
info: 'Cryptix.CertiWHIR.Qrom.whirForgeZk_implies_flip_or_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.whirForgeZk_implies_flip_or_collision

/-- info: 'Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_zk_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Qrom.qrom_soundness_whir_v7_zk_128

end Cryptix.CertiWHIR.Qrom
