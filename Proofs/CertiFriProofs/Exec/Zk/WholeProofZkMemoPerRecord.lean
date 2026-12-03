import CertiFriProofs.Exec.Zk.WholeProofZkMemoAssembled
import CertiFriProofs.Exec.Zk.WholeProofZkMemoKeys

/-!
# Whole-proof zero knowledge with a circuit per challenge record

The numerator of a circuit of the shipped batch reads the challenges drawn before `ζ`: the
lookup terms carry `β`, `γ` and the constraints are combined with powers of `α`. One circuit for
all records cannot describe the honest prover. Here the circuit is a function of the record:
`circOf C₀ NumOf x` is the base circuit `C₀` (heights `N`, generators `g`, layers, mask layer,
denominators, basis, which the challenges do not change) with the numerators `NumOf x`. The
prover's randomness `Rand C₀ WR` depends on the shape only, so it is the randomness of every
`circOf C₀ NumOf x`; the decoding `dec x : HChal (circOf C₀ NumOf x) WR`, the view maps `V x`
and the per-mask core samples `HCoreM rd (dec x)` are per record, and `hiding_hvzk_heights_mask`
applies at each record (`algGap_mask` with `C := circOf C₀ NumOf x`).

* `relP`: the claims, a table covering the fixed tree, and a witness honest at all but a
  fraction `εL` of the stage-2 pairs `(β, γ)`, honest for the circuit of every record whose run
  has those `(β, γ)`.
* `wholeProofSimP`: the per-mask simulator with per-record circuits.
* `nizk_hidingSingleMemoP`: the theorem from the named parts.
* `nizk_hidingSingleMemoP_assembled`: with the query bound, the real and dummy freshness, the
  layout opening (`pub` canonical, `LayOpensP` for every layout), the law of `(β, γ)`, the
  bad-record bound and both unpredictability bounds (`CodeKeysFrom`) discharged.
-/

namespace CertiFri.Zk.WholeProof

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.P3.ByteZk (progRun expect_eq_avg_progRun)
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights CertiFri.Zk.HidingHeightsMask
open CertiFri.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The circuit of a record -/

section Circ

variable {n w S P R : ℕ} {Cf : Type}

/-- The numerators of the circuits, as `HCircuit.Num`. -/
abbrev NumFam (n w P : ℕ) : Type :=
  Fin n → (Fin P → Fp3Model) → MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin 3)) Fp3Model[X]

/-- **The circuit of the record `x`**: the shape of `C₀` with the numerators `NumOf x`. -/
def circOf (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)
    (x : Cf) : HCircuit GoldilocksField Fp3Model 3 n w S P R :=
  { C₀ with Num := NumOf x }

/-- The shape conditions do not read the numerators. -/
theorem hShapeOk_circOf {C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R} (hC : HShapeOk C₀)
    (NumOf : Cf → NumFam n w P) (x : Cf) : HShapeOk (circOf C₀ NumOf x) :=
  ⟨hC.prime, hC.denMonic, hC.S_pos, hC.N_pos, hC.g_ne, hC.g_pow, hC.g_N⟩

end Circ

/-! ## The simulator, the runs and the named obligations -/

section Defs

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- The honest view at the record `toC c`, for the circuit of that record and the witness at the
`(β, γ)` of `c`. -/
noncomputable def viewAtP (toC : RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (wt : WitBG n w P) (c : RunChal)
    (r : Rand C₀ WR) : HView (dec (toC c)) β :=
  realView (circOf C₀ NumOf (toC c)) (dec (toC c)) (V (toC c)) (witAt wt c).1 (witAt wt c).2 r

/-- **The per-mask simulator with a circuit per record.** -/
noncomputable def wholeProofSimP (rd : Fin n → Fin P → Prop) [DecidableRel rd] (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (nF H L B : ℕ) :
    KStmt → ((∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest)) →
      ByteArray × Log ByteAns :=
  fun s ρ =>
    let c := streamChal pk fuel dummy s.1 ρ.2.1 ρ.2.2
    progRun (codeK pk fuel s (lay c (assembleM rd (dec (toC c)) (V (toC c)) (ρ.1 (toC c))))
      (saltsOf ρ.2.1)) [] (List.ofFn ρ.2.2)

/-- `AlgRealizesRunK` with a circuit per record. -/
def AlgRealizesRunP (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (s : KStmt) (toC : RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (wt : WitBG n w P) : Prop :=
  ∀ (r : Rand C₀ WR) (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    algPartOf (proofK G pk fuel s (algOf wt r) salts) =
      pub (runChalOf G pk (algOf wt r) salts s.1 fuel)
        (viewAtP C₀ NumOf toC dec V wt (runChalOf G pk (algOf wt r) salts s.1 fuel) r)

/-- `LayOpensK` with a circuit per record. -/
def LayOpensP (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) : Prop :=
  ∀ c v (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    runChalOf G pk (lay c v) salts s.1 fuel = c →
      algPartOf (proofK G pk fuel s (lay c v) salts) = pub c v

/-- The premises of the layout hybrid with a circuit per record. -/
def CompPremisesP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (s : KStmt) (wt : WitBG n w P) :
    Prop :=
  Rel s wt ∧ AlgRealizesRunP C₀ NumOf pk fuel algOf s toC dec V pub wt ∧
    LayOpensP C₀ NumOf pk fuel s toC dec lay pub ∧
    (∀ r c v, ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v)) ∧
    (∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))

/-- The programmed run of the keyed prover. -/
def realRunP (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (algOf wt r) (saltsOf σ)) [] (List.ofFn ω)

/-- The layout of the honest view at the challenges of the stream run on `dummy`. -/
noncomputable def layAlgP (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : HidingAlg :=
  lay (streamChal pk fuel dummy s.1 σ ω)
    (viewAtP C₀ NumOf toC dec V wt (streamChal pk fuel dummy s.1 σ ω) r)

/-- The programmed run of the memoized code on the layout of the honest view. -/
noncomputable def layRunP (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (layAlgP C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
    (saltsOf σ)) [] (List.ofFn ω)

/-- The layout hybrid with a circuit per record. -/
def LayHybridCloseP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremisesP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          expect accept (D (realRunP C₀ pk fuel algOf s wt r σω.1 σω.2).1)
            (realRunP C₀ pk fuel algOf s wt r σω.1 σω.2).2)) -
        avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          expect accept (D (layRunP C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (layRunP C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).2))| ≤ ε

/-- `LayoutFreshK` with a circuit per record. -/
def LayoutFreshP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremisesP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel s
        (layAlgP C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2) (saltsOf σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- `FreshAgreeK` with a circuit per record. -/
def FreshAgreeP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) : Prop :=
  ∀ s wt, CompPremisesP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ r σ ω, ProgFresh (codeK pk fuel s (algOf wt r) (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s dummy (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s (layAlgP C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
        (saltsOf σ)) [] (List.ofFn ω) →
      (realRunP C₀ pk fuel algOf s wt r σ ω).1 =
          (layRunP C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1 ∧
        (∀ x, ¬ H₁ s wt r σ ω x →
          (realRunP C₀ pk fuel algOf s wt r σ ω).2.dlookup x = (M s wt r σ ω).dlookup x) ∧
        (∀ x, ¬ H₂ s wt r σ ω x →
          (layRunP C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2.dlookup x =
            (M s wt r σ ω).dlookup x)

/-- `HiddenUnhitK` with a circuit per record. -/
def HiddenUnhitP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremisesP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σω.1 σω.2 x)
            (D (layRunP C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σω.1 σω.2 x)
            (D (layRunP C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2))) ≤ ε

/-- **The relation with a circuit per record**: the claims, a table covering the fixed tree, and
a witness honest at all but a fraction `εL` of the pairs `(β, γ)`, for the circuit of every
record `toC c` with `c` at those `(β, γ)`. -/
def relP (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (toC : RunChal → Cf)
    (εL : ℝ) : KStmt → WitBG n w P → Prop :=
  fun s wt => claimsOf wt = s.1 ∧ Cover (saltedMats pk.fixed pk.fixedSalt) s.2 ∧
    avg (fun bg : Fp3Model × Fp3Model => DecodeZk.ind (¬ ∀ c : RunChal,
      (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
        HHonest (circOf C₀ NumOf (toC c)) (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)) ≤ εL

/-- `LayReproduces` with a circuit per record. -/
def LayReproducesP (pk : ProvingKey) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (toC : RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (wt : WitBG n w P) : Prop :=
  ∀ (c : RunChal) (r : Rand C₀ WR),
    algPartAt pk (algOf wt r) c = algPartAt pk (lay c (viewAtP C₀ NumOf toC dec V wt c r)) c

end Defs

/-! ## The layout obligations with the canonical `pub` -/

section Layout

variable {n w S P R WR : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

theorem layOpensP_algPartAt (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) :
    LayOpensP C₀ NumOf pk fuel s toC dec lay (fun c v => algPartAt pk (lay c v) c) :=
  fun c v G salts h => by rw [algPartOf_proofK, h]

theorem algRealizesRunP_of_reproduces (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (s : KStmt) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (wt : WitBG n w P)
    (h : LayReproducesP C₀ NumOf pk algOf toC dec V lay wt) :
    AlgRealizesRunP C₀ NumOf pk fuel algOf s toC dec V (fun c v => algPartAt pk (lay c v) c)
      wt :=
  fun r G salts => by
    rw [algPartOf_proofK]
    exact h _ r

theorem layReproducesP_const (pk : ProvingKey) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (a : HidingAlg)
    (wt : WitBG n w P) :
    LayReproducesP C₀ NumOf pk (fun _ _ => a) toC dec V (fun _ _ => a) wt :=
  fun _ _ => rfl

end Layout

/-! ## The algebraic gap at a record and the composition -/

section Compose

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- Good records: `HGoodM` and the FRI conditions, for the circuit of the record. -/
def FriGoodAtP (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model)
    (x : Cf) : Prop :=
  HGoodM rd (circOf C₀ NumOf x) (dec x) ∧
    ByteZk.FriGood (circOf C₀ NumOf x) (dec x) (rs x) (Q x) (Pq x) (sc x)

/-- The indicator of a bad record or a dishonest witness at the challenges `c`. -/
noncomputable def badAtP (rd : Fin n → Fin P → Prop) [DecidableRel rd] (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model)
    (wt : WitBG n w P) (c : RunChal) : ℝ :=
  DecodeZk.ind (¬ (FriGoodAtP C₀ NumOf rd dec rs Q Pq sc (toC c) ∧
    HHonest (circOf C₀ NumOf (toC c)) (witAt wt c).1 (witAt wt c).2))

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The per-mask algebraic gap at a record**, for the circuit of the record. -/
theorem algGap_maskP (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (sc : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (x : Cf) (wt : Wit n w P) (T : HView (dec x) β → ℝ) (hT0 : ∀ v, 0 ≤ T v)
    (hT1 : ∀ v, T v ≤ 1) :
    |avg (fun r : Rand C₀ WR =>
        T (realView (circOf C₀ NumOf x) (dec x) (friV rs cw Q Pq sc er x) wt.1 wt.2 r)) -
      avg (fun core : HCoreM rd (dec x) =>
        T (assembleM rd (dec x) (friV rs cw Q Pq sc er x) core))| ≤
      DecodeZk.ind (¬ (FriGoodAtP C₀ NumOf rd dec rs Q Pq sc x ∧
        HHonest (circOf C₀ NumOf x) wt.1 wt.2)) :=
  algGap_mask (circOf C₀ NumOf x) (hShapeOk_circOf hC NumOf x) hR rd (hread x)
    (Cf := Unit) (fun _ => dec x) (fun _ => rs x) (fun _ => cw x) (fun _ => Q x)
    (fun _ => Pq x) (fun _ => sc x) (fun _ => er x) () wt T hT0 hT1

/-- **The keyed prover against the per-record simulator, from the layout hybrid.** -/
theorem hvzk_of_layHybridP (Rel : KStmt → WitBG n w P → Prop) (hC : HShapeOk C₀) (hR : 0 < R)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {N Q2 : ℕ} {ε : ℝ}
    (hq : ∀ st wt ρ, (wholeProveK C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hhyb : LayHybridCloseP C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er)
      lay pub nF H L B Q2 ε)
    (st : KStmt) (wt : WitBG n w P)
    (hprem : CompPremisesP C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay
      pub st wt)
    (D : ByteArray → OracleComp ByteAns Bool) (hD : ∀ π, (D π).QueryBound Q2) :
    |avg (fun ρ : Rand C₀ WR × SaltRnd nF H L => expect (fun π P => expect accept (D π) P)
        (wholeProveK C₀ pk fuel algOf nF H L st wt ρ) []) -
      avg (fun ρ' => expect accept
        (D (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B
          st ρ').1)
        (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B
          st ρ').2)| ≤
      ε + avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAtP C₀ NumOf rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) := by
  set V := friV rs cw Q Pq sc er with hV
  let T : (σω : SaltRnd nF H L × (Fin B → Digest)) →
      HView (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) β → ℝ := fun σω v =>
    expect accept (D (progRun (codeK pk fuel st (lay (streamChal pk fuel dummy st.1 σω.1 σω.2)
        v) (saltsOf σω.1)) [] (List.ofFn σω.2)).1)
      (progRun (codeK pk fuel st (lay (streamChal pk fuel dummy st.1 σω.1 σω.2) v)
        (saltsOf σω.1)) [] (List.ofFn σω.2)).2
  have hT0 : ∀ σω v, 0 ≤ T σω v := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hT1 : ∀ σω v, T σω v ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  have hreal : avg (fun ρ : Rand C₀ WR × SaltRnd nF H L =>
      expect (fun π P => expect accept (D π) P) (wholeProveK C₀ pk fuel algOf nF H L st wt ρ)
        []) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        expect accept (D (realRunP C₀ pk fuel algOf st wt r σω.1 σω.2).1)
          (realRunP C₀ pk fuel algOf st wt r σω.1 σω.2).2)) := by
    have e : ∀ ρ : Rand C₀ WR × SaltRnd nF H L,
        expect (fun π P => expect accept (D π) P) (wholeProveK C₀ pk fuel algOf nF H L st wt ρ)
          [] = avg (fun ω : Fin B → Digest =>
            expect accept (D (realRunP C₀ pk fuel algOf st wt ρ.1 ρ.2 ω).1)
              (realRunP C₀ pk fuel algOf st wt ρ.1 ρ.2 ω).2) := fun ρ =>
      expect_eq_avg_progRun (fun π P => expect accept (D π) P) _ N B (hq st wt ρ) hNB []
    refine (congrArg avg (funext e)).trans ?_
    exact avg_swap3 (fun r σ ω => expect accept (D (realRunP C₀ pk fuel algOf st wt r σ ω).1)
      (realRunP C₀ pk fuel algOf st wt r σ ω).2)
  have hsim : avg (fun ρ' : (∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest) =>
      expect accept (D (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st
        ρ').1)
        (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st ρ').2) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))) := by
    refine (avg_prod _).trans ((avg_comm _).trans (congrArg avg (funext fun σω => ?_)))
    exact avg_pi_eval (F := fun x => HCoreM rd (dec x))
      (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))
      (fun core => T σω (assembleM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2)))
        (V (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))
  have hlayT : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      expect accept (D (layRunP C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2).1)
        (layRunP C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2).2)) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        T σω (viewAtP C₀ NumOf toC dec V wt (streamChal pk fuel dummy st.1 σω.1 σω.2) r))) :=
    rfl
  have hgap : |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      T σω (viewAtP C₀ NumOf toC dec V wt (streamChal pk fuel dummy st.1 σω.1 σω.2) r))) -
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) core)))| ≤
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAtP C₀ NumOf rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) :=
    (abs_avg_sub_le_avg _ _).trans (avg_mono fun σω =>
      algGap_maskP C₀ NumOf hC hR rd hread dec rs cw Q Pq sc er
        (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))
        (witAt wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) (T σω) (hT0 σω) (hT1 σω))
  have hh := hhyb st wt hprem D hD
  rw [hlayT] at hh
  rw [hreal, hsim]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hgap)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The layout hybrid from freshness, agreement and hidden keys**, per record. -/
theorem layHybridCloseP_of_parts (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) {β : Type}
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) {Q2 : ℕ} {εr εd εl εh : ℝ}
    (hfr : RealFreshK Rel C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFreshK Rel pk fuel dummy nF H L B εd)
    (hfl : LayoutFreshP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (hag : FreshAgreeP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂)
    (hhid : HiddenUnhitP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2 εh) :
    LayHybridCloseP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B Q2
      (εr + εd + εl + εh) := by
  intro st wt hprem D hD
  have key := abs_avg_accept_sub_le₂ D
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C₀ WR) =>
      realRunP C₀ pk fuel algOf st wt r σω.1 σω.2)
    (fun σω r => layRunP C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
    (fun σω r => M st wt r σω.1 σω.2) (fun σω r => H₁ st wt r σω.1 σω.2)
    (fun σω r => H₂ st wt r σω.1 σω.2)
    (fun σω r =>
      ProgFresh (wholeProveK C₀ pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st (layAlgP C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
        (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r hs => hag st wt hprem r σω.1 σω.2 hs.1 hs.2.1 hs.2.2)
  refine key.trans ?_
  have hbad := avg_ind_and3_le (a := εr) (b := εd) (c := εl)
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C₀ WR) =>
      ProgFresh (wholeProveK C₀ pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2))
    (fun σω _ => ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r => ProgFresh (codeK pk fuel st
      (layAlgP C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2) (saltsOf σω.1)) []
      (List.ofFn σω.2))
    (hfr st wt hprem.1) (by simpa only [avg_const] using hfd st wt hprem.1) (hfl st wt hprem)
  have hhid' := hhid st wt hprem D hD
  exact (add_le_add hbad hhid').trans_eq (by ring)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The bad records and the dishonest witnesses of the stream run**, per record. -/
theorem avg_badAtP_le (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (rd : Fin n → Fin P → Prop) [DecidableRel rd] (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model)
    {εL εbad δBG : ℝ}
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtP C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) (st : KStmt) (wt : WitBG n w P)
    (hR : relP C₀ NumOf claimsOf pk toC εL st wt) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      badAtP C₀ NumOf rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) ≤
      εbad + (εL + δBG) := by
  let f : Fp3Model × Fp3Model → ℝ := fun bg => DecodeZk.ind (¬ ∀ c : RunChal,
    (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
      HHonest (circOf C₀ NumOf (toC c)) (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)
  have hf0 : ∀ a, 0 ≤ f a := fun a => DecodeZk.ind_nonneg _
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    show DecodeZk.ind _ ≤ 1
    unfold DecodeZk.ind
    split <;> norm_num
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
      badAtP C₀ NumOf rd toC dec rs Q Pq sc wt (streamChal pk fuel dummy st.1 σω.1 σω.2) ≤
        DecodeZk.ind (¬ FriGoodAtP C₀ NumOf rd dec rs Q Pq sc
          (toC (streamChal pk fuel dummy st.1 σω.1 σω.2))) +
        f (GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.beta,
          GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.gamma) := by
    intro σω
    refine (DecodeZk.ind_mono fun h => ?_).trans (DecodeZk.ind_or_le _ _)
    rcases not_and_or.mp h with h | h
    · exact Or.inl h
    · exact Or.inr fun hall => h (hall _ rfl)
  have h1 := hbad st.1
  have h2 := hBG st.1 f hf0 hf1
  have h3 : avg f ≤ εL := hR.2.2
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  linarith

end Compose

/-! ## Unpredictability from the origin of the keys -/

section Unpred

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- `proverUnpredictable_of_keys` for any relation whose statements carry a covering table. -/
theorem proverUnpredictable_of_keys' (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop} {N wd : ℕ}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hq : ∀ st wt ρ, (wholeProveK C₀ pk fuel algOf nF H L st wt ρ).QueryBound N)
    (hw : ∀ st x, (W st x).card ≤ wd) :
    ProverUnpredictable Rel (wholeProveK C₀ pk fuel algOf nF H L)
      (N * ((wd : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) := by
  intro st wt hR x
  have hpt : ∀ ρ : Rand C₀ WR × SaltRnd nF H L,
      prob (fun _ P => x ∈ P.keys) (wholeProveK C₀ pk fuel algOf nF H L st wt ρ) [] ≤
        N * ((wd : ℝ) / Fintype.card Digest) + DecodeZk.ind (SaltHit ρ.2 x) := fun ρ => by
    refine (prob_mem_keys_le_of_QOK (W st) (SaltHit ρ.2) (hq st wt ρ)
      (hK st (algOf wt ρ.1) ρ.2 (hcov st wt hR) (hok wt ρ.1)) x).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    exact_mod_cast hw st x
  have hs : avg (fun ρ : Rand C₀ WR × SaltRnd nF H L => DecodeZk.ind (SaltHit ρ.2 x)) =
      avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) := by
    rw [avg_prod]
    show avg (fun _ : Rand C₀ WR => avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x))) =
      _
    exact avg_const _
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_const, hs]
  exact add_le_add le_rfl (avg_saltHit_le x)

/-- **`SimUnpredictable` of the per-record simulator from `CodeKeysFrom`.** -/
theorem simUnpredictableP_of_keys (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) {β : Type}
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop} {N wd : ℕ}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ c v, Ok (lay c v))
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B)
    (hw : ∀ st x, (W st x).card ≤ wd) :
    SimUnpredictable Rel (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B)
      (B * ((wd : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) := by
  classical
  intro st wt hR x
  rw [← avg_indicator, avg_ite_eq_avg_ind]
  have hpt : ∀ ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest),
      DecodeZk.ind (x ∈ (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st
        ρ').2.keys) ≤
        DecodeZk.ind (∃ i, ρ'.2.2 i ∈ W st x) + DecodeZk.ind (SaltHit ρ'.2.1 x) := fun ρ' =>
    ind_mem_keys_progRun_le (W st) (SaltHit ρ'.2.1) (hq st _ _ ρ'.2.1) hNB
      (hK st _ ρ'.2.1 (hcov st wt hR) (hok _ _)) x ρ'.2.2
  refine (avg_mono hpt).trans ?_
  have e1 : avg (fun ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (∃ i, ρ'.2.2 i ∈ W st x)) =
      avg (fun ω : Fin B → Digest => DecodeZk.ind (∃ i, ω i ∈ W st x)) := by
    rw [avg_prod]
    show avg (fun _ : ∀ y : Cf, HCoreM rd (dec y) =>
      avg (fun q : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (∃ i, q.2 i ∈ W st x))) = _
    rw [avg_const, avg_prod]
    show avg (fun _ : SaltRnd nF H L =>
      avg (fun ω : Fin B → Digest => DecodeZk.ind (∃ i, ω i ∈ W st x))) = _
    exact avg_const _
  have e2 : avg (fun ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (SaltHit ρ'.2.1 x)) =
      avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) := by
    rw [avg_prod]
    show avg (fun _ : ∀ y : Cf, HCoreM rd (dec y) =>
      avg (fun q : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (SaltHit q.1 x))) = _
    rw [avg_const, avg_prod]
    show avg (fun σ : SaltRnd nF H L =>
      avg (fun _ : Fin B → Digest => DecodeZk.ind (SaltHit σ x))) = _
    exact congrArg avg (funext fun σ => avg_const _)
  rw [avg_add, e1, e2]
  exact add_le_add (avg_ind_exists_mem_le (W st x) B |>.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hw st x)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) (avg_saltHit_le x)

end Unpred

/-! ## The theorem -/

section Main

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **HVZK of the keyed prover against the per-record simulator**, from the named parts. -/
theorem hvzkRom_hidingSingleMemoP (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (sc : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    {N Q2 : ℕ} {εr εd εl εh εbad δBG : ℝ}
    (hq : ∀ st wt ρ, (wholeProveK C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hreal : ∀ st wt, relP C₀ NumOf claimsOf pk toC εL st wt →
      AlgRealizesRunP C₀ NumOf pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpensP C₀ NumOf pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfr : RealFreshK (relP C₀ NumOf claimsOf pk toC εL) C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFreshK (relP C₀ NumOf claimsOf pk toC εL) pk fuel dummy nF H L B εd)
    (hfl : LayoutFreshP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgreeP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhitP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtP C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) :
    HvzkRom (relP C₀ NumOf claimsOf pk toC εL) (wholeProveK C₀ pk fuel algOf nF H L)
      (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)
      Q2 ((εr + εd + εl + εh) + (εbad + (εL + δBG))) := by
  intro st wt hRel D hD
  have hprem : CompPremisesP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy
      toC dec (friV rs cw Q Pq sc er) lay pub st wt :=
    ⟨hRel, hreal st wt hRel, hlay st, hdimR wt, hdimD⟩
  have hhyb := layHybridCloseP_of_parts C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel
    algOf dummy toC dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂ hfr hfd hfl hag hhid
  refine (hvzk_of_layHybridP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) hC hR rd hread pk fuel
    algOf dummy toC dec rs cw Q Pq sc er lay pub hq hNB hhyb st wt hprem D hD).trans ?_
  exact add_le_add le_rfl
    (avg_badAtP_le C₀ NumOf claimsOf pk fuel dummy rd toC dec rs Q Pq sc hbad hBG st wt hRel)

open Classical in
/-- **Zero knowledge of the whole hiding single proof with a circuit per record**, from the named
parts. -/
theorem nizk_hidingSingleMemoP (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (sc : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16))) {N Q1 Q2 hfix : ℕ}
    {εr εd εl εh εbad δBG δP δS : ℝ}
    (hq : ∀ st wt ρ, (wholeProveK C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hreal : ∀ st wt, relP C₀ NumOf claimsOf pk toC εL st wt →
      AlgRealizesRunP C₀ NumOf pk fuel algOf st toC dec (friV rs cw Q Pq sc er) pub wt)
    (hlay : ∀ st, LayOpensP C₀ NumOf pk fuel st toC dec lay pub)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfr : RealFreshK (relP C₀ NumOf claimsOf pk toC εL) C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFreshK (relP C₀ NumOf claimsOf pk toC εL) pk fuel dummy nF H L B εd)
    (hfl : LayoutFreshP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub nF H L B εl)
    (hag : FreshAgreeP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay pub M H₁ H₂)
    (hhid : HiddenUnhitP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay pub M H₁ H₂ Q2 εh)
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAtP C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG)
    (hP : ProverUnpredictable (relP C₀ NumOf claimsOf pk toC εL)
      (wholeProveK C₀ pk fuel algOf nF H L) δP)
    (hS : SimUnpredictable (relP C₀ NumOf claimsOf pk toC εL)
      (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B) δS)
    (hε : 0 ≤ (εr + εd + εl + εh) + (εbad + (εL + δBG))) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (relP C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProveK C₀ pk fuel algOf nF H L) -
      simGame (relP C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((εr + εd + εl + εh) + (εbad + (εL + δBG))) + (treeQ hfix + Q1 : ℕ) * (δP + δS) :=
  nizk_of_hvzkRom _ (keyedA1 ms A1) A2 _ _ (qb_keyedA1 ms A1 hh hA1) hA2
    (hvzkRom_hidingSingleMemoP C₀ NumOf hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec
      rs cw Q Pq sc er lay pub M H₁ H₂ hq hNB hreal hlay hdimR hdimD hfr hfd hfl hag hhid hbad
      hBG)
    hP hS hε hδP hδS

open Classical in
/-- **Zero knowledge of the whole hiding single proof with a circuit per record, assembled**:
the query bound, the real and dummy freshness, the layout opening (canonical `pub`), the law of
`(β, γ)`, the bad-record bound and both unpredictability bounds discharged; the remaining
hypotheses are shape conditions, the interface of the concrete maps (`LayReproducesP`,
`ClaimShapeEq`, `SameDimsK`, `ReadsOnly`, `HShapeOk`), the deterministic key origin
`CodeKeysFrom`, and the layout-hybrid residuals `LayoutFreshP`, `FreshAgreeP`,
`HiddenUnhitP`. -/
theorem nizk_hidingSingleMemoP_assembled (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt16)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF wd : ℕ} {εl εh : ℝ} (hεl : 0 ≤ εl) (hεh : 0 ≤ εh)
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ c v, DimsLe pk (lay c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAtP C₀ NumOf rd dec rs Q Pq sc x)
    (htoAlg : ∀ c, toAlg (toC c) = algSampleRC kOpen c)
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshD : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc)
    (hrep : ∀ st wt, relP C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay wt)
    (hdimR : ∀ wt r c v,
      ClaimShapeEq pk (algOf wt r) (lay c v) ∧ SameDimsK pk (algOf wt r) (lay c v))
    (hdimD : ∀ c v, ClaimShapeEq pk dummy (lay c v) ∧ SameDimsK pk dummy (lay c v))
    (hfl : LayoutFreshP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay (fun c v => algPartAt pk (lay c v) c) nF H L B εl)
    (hag : FreshAgreeP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay (fun c v => algPartAt pk (lay c v) c) M H₁ H₂)
    (hhid : HiddenUnhitP C₀ NumOf (relP C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun c v => algPartAt pk (lay c v) c) M H₁ H₂ Q2 εh)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hokL : ∀ c v, Ok (lay c v)) (hw : ∀ st x, (W st x).card ≤ wd)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (relP C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProveK C₀ pk fuel algOf nF H L) -
      simGame (relP C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSimP C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hq : ∀ st wt ρ, (wholeProveK C₀ pk fuel algOf nF H L st wt ρ).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st wt ρ =>
    qb_hidingSingleProveMOWith (hdl wt ρ.1) (saltsOf ρ.2) st.1 fuel st.2
  have hqD : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st σ =>
    qb_hidingSingleProveMOWith hdlD (saltsOf σ) st.1 fuel st.2
  have hqL : ∀ st c v (σ : SaltRnd nF H L), (codeK pk fuel st (lay c v) (saltsOf σ)).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st c v σ =>
    qb_hidingSingleProveMOWith (hdlL c v) (saltsOf σ) st.1 fuel st.2
  have hcov : ∀ st wt, relP C₀ NumOf claimsOf pk toC εL st wt →
      Cover (saltedMats pk.fixed pk.fixedSalt) st.2 := fun _ _ h => h.2.1
  have hbad := wholeBadBound_memo (nF := nF) (H := H) (L := L) oR pk fuel dummy toC toAlg
    (FriGoodAtP C₀ NumOf rd dec rs Q Pq sc) hgood Mz MS MP C1 Qc hfuel htoAlg
    (fun cl σ => qb_hidingSingleProofO hdlD (saltsOf σ) cl fuel) hBD hM hMS hMP hshD hround hQc
  have hε0 := epsMemo_nonneg pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS
  have hb0 : 0 ≤ ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
      lawLoss fuel kOpen Mz MS MP C1 := by
    have h1 : 0 ≤ ByteZk.algBad kOpen := by unfold ByteZk.algBad; positivity
    have h2 : (0 : ℝ) ≤ 2 / (Goldilocks.order : ℝ) ^ 3 := by positivity
    have := lawLoss_nonneg fuel kOpen Mz MS MP C1
    linarith
  have hBG := streamBGLaw_of_dims (nF := nF) (H := H) (L := L) pk fuel dummy hdlD hBD
  have hδBG : 0 ≤ deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD) := by
    have := hBG #[] (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    simpa only [avg_const, zero_add] using this
  have hu : ∀ M' : ℕ, (0 : ℝ) ≤ M' * ((wd : ℝ) / Fintype.card Digest) +
      ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) := fun _ => by positivity
  exact nizk_hidingSingleMemoP C₀ NumOf hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec
    rs cw Q Pq sc er lay (fun c v => algPartAt pk (lay c v) c) M H₁ H₂ ms hq hB
    (fun st wt hRel => algRealizesRunP_of_reproduces C₀ NumOf pk fuel algOf st toC dec _ lay wt
      (hrep st wt hRel))
    (fun st => layOpensP_algPartAt C₀ NumOf pk fuel st toC dec lay) hdimR hdimD
    (realFreshK_of_shape _ C₀ pk fuel algOf hq hB hfuel hH hL hms hnR hcov)
    (dummyFreshK_of_shape _ pk fuel dummy hqD hB hfuel hH hL hmsD hnR hcov)
    hfl hag hhid hbad hBG
    (proverUnpredictable_of_keys' C₀ _ pk hcov fuel algOf hK hok hq hw)
    (simUnpredictableP_of_keys C₀ NumOf rd _ pk hcov fuel dummy toC dec _ lay hK hokL hqL hB hw)
    (by linarith) (hu _) (hu _) hh A1 A2 hA1 hA2

end Main

end CertiFri.Zk.WholeProof
