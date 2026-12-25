import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenGen
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoSaltFree
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZk

/-!
# The hidden keys are rarely hit: the structural half

`SaltIdealP` for the middle log `agreeLogP` and the hidden keys `hidP₁`, `hidP₂`, with the leaf
predicate `SaltLeaf` and `U = (nF + 3) · H · L`, hence `HiddenUnhit` at the form of
`nizk_hidingSingle_disch`.

Fix the randomness `r` and the stream `ω`. The challenges `c₀` of the salt-free stream prefix of
`dummy` (`streamPrefix`) are those of every good stream run (`streamChal_eq_streamPrefix`), so on
every good table the layout engine is `b = lay cl c₀ v`, `v` the honest view at `c₀`, and the
real engine `a = algOf wt r` and `b` both draw `c₀` (`chal_eq_of_fresh`). Both runs are then
the runs of the frozen engines `a° = freezeAlg a c₀ A₀ O₀ F₀`, `b° = freezeAlg b c₀ A₀ O₀ F₀`,
with the absorbed values `A₀`, `O₀`, `F₀` of `a` at `c₀`, which `b` shares by `LayReproducesP`
(`progEq_proofMO_freeze`).

`K` is the set of coordinates where the frozen rows of `a` and `b` differ. On two good tables
`σ`, `σ' = mixOn K σ τ`:

* the four runs `(a°, σ)`, `(a°, σ')`, `(b°, σ)`, `(b°, σ')` have pairwise `GenE`-related logs
  (`gen_progRun`), so the shared entries of the real and the layout log are the same
  (`agreeLog_four`);
* the layout proofs on `σ` and `σ'` have the same algebraic part (`LayOpens`) and open the same
  salts when the salts are read only where the rows agree (`OpenedAgree`), so they are equal;
* a key of either log outside the shared entries is the leaf of a coordinate of `K`, ending with
  the salt there (`hidden_left`, `hidden_right`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Cryptix.CertiFRI.Exec
open Polynomial

/-! ## Leaf keys -/

section Keys

variable {nF H L : ℕ}

/-- **A salted leaf key determines its row bytes and its salt**: the salt is the last sixteen
bytes. -/
theorem saltLeafKey_inj (e : ByteArray) (s : Wire.Salt) (e' : ByteArray) (s' : Wire.Salt)
    (h : saltLeafKey e s = saltLeafKey e' s') : e = e' ∧ s = s' := by
  have hp := congrArg (fun x : DomainSep.KeyedInput => x.payload.data.toList) h
  simp only [saltLeafKey, DomainSep.leafInput, ByteArray.data_append, Array.toList_append] at hp
  obtain ⟨h1, h2⟩ := List.append_inj' hp
    (by rw [DomainSep.salt_toBytes_length, DomainSep.salt_toBytes_length])
  exact ⟨Encoding.bytes_eq_of_toList h1,
    DomainSep.salt_toBytes_injective (Encoding.bytes_eq_of_toList h2)⟩

theorem saltLeaf_saltLeafKey (e : ByteArray) (k : SaltCoord nF H L) (a : Wire.Salt) :
    SaltLeaf (saltLeafKey e a) k a := by
  show a.toBytes.data.toList <:+ (e ++ a.toBytes).data.toList
  rw [ByteArray.data_append, Array.toList_append]
  exact List.suffix_append _ _

end Keys

/-! ## The premises on one engine -/

section GenOk

variable {nF H L : ℕ} {pk : ProvingKey} {x₁ x₂ : HidingAlg} {c₀ : RunChal} {O₀ : Opened}

theorem GenOk.left (h : GenOk pk x₁ x₂ c₀ O₀ nF H L) : GenOk pk x₁ x₁ c₀ O₀ nF H L where
  d1 := rfl
  d2 := rfl
  d3 := rfl
  dR _ := rfl
  f1 := h.f1
  f2 := h.f2
  f3 := h.f3
  fR := h.fR
  nR := h.nR
  hIn := h.hIn
  hRd := h.hRd

theorem GenOk.right (h : GenOk pk x₁ x₂ c₀ O₀ nF H L) : GenOk pk x₂ x₂ c₀ O₀ nF H L where
  d1 := rfl
  d2 := rfl
  d3 := rfl
  dR _ := rfl
  f1 := by rw [← h.d1]; exact h.f1
  f2 := by rw [← h.d2]; exact h.f2
  f3 := by rw [← h.d3]; exact h.f3
  fR i hi := by rw [← h.dR i]; exact h.fR i hi
  nR := h.nR
  hIn sr := by rw [← h.d1, ← h.d2, ← h.d3]; exact h.hIn sr
  hRd sr i hi := by rw [← h.dR i]; exact h.hRd sr i hi

end GenOk

/-! ## The frozen challenge prefix -/

section Prefix

/-- **The frozen part has the challenge prefix of `x`** when the run of `x` draws the challenges
`c₀` and `x` takes the absorbed values `A₀`, `O₀`, `F₀` at them. -/
theorem progEq_chalPrefixMO_freeze (pk : ProvingKey) (x : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (fuel : ℕ) (l : Log ByteAns) (ω : List Digest)
    (c₀ : RunChal) (A₀ : Array Ext) (O₀ : Opened) (F₀ : Array Ext)
    (hc : chalOfPair ((progRun (chalPrefixMO x salts pk cl fuel) l ω).1.1.1,
      (progRun (chalPrefixMO x salts pk cl fuel) l ω).1.2.1) = c₀)
    (hA : x.accs c₀.stark.beta c₀.stark.gamma = A₀) (hO : x.opened c₀.stark = O₀)
    (hF : x.finalPoly c₀.stark c₀.sched c₀.betas = F₀) :
    ProgEq (chalPrefixMO (freezeAlg x c₀ A₀ O₀ F₀) salts pk cl fuel)
      (chalPrefixMO x salts pk cl fuel) l ω := by
  obtain ⟨S, hS⟩ : ∃ S, progRun (starkRunMO pk x salts cl) l ω = S := ⟨_, rfl⟩
  obtain ⟨Fo, hFo⟩ : ∃ Fo, progRun (friOutMO pk.pub.sys.fri x salts S.1.1.ch fuel
      (claimsOfRun pk.pub S.1.1 (x.opened S.1.1.ch)) S.1.1.state) S.2
      (progRest (starkRunMO pk x salts cl) l ω) = Fo := ⟨_, rfl⟩
  have hc' : chalOfPair (S.1.1, Fo.1.1) = c₀ := by
    rw [← hc, ← hFo, ← hS]
    simp only [chalPrefixMO, progRun_bind₂, progRun_pure]
  subst hc'
  unfold chalPrefixMO
  refine progEq_bind (progEq_starkRunMO x (freezeAlg x _ A₀ O₀ F₀) salts pk cl l ω S hS rfl rfl
    hA.symm rfl) ?_
  have hO' : (freezeAlg x (chalOfPair (S.1.1, Fo.1.1)) A₀ O₀ F₀).opened S.1.1.ch =
      x.opened S.1.1.ch := hO.symm
  rw [hS, hO']
  refine progEq_bind (progEq_friOutMO x _ salts _ _ fuel _ _ _ _ Fo hFo (fun i hi => ?_)
    hF.symm) (progEq_refl _ _ _)
  have hb := nthD_progRun_friOutMO_betas x salts S.1.1.ch fuel S.1.1.state S.2
    (progRest (starkRunMO pk x salts cl) l ω) pk.pub.sys.fri _ hi (Fo.1.1.rounds, [])
  rw [hFo] at hb
  rw [hb]
  rfl

end Prefix

/-! ## The frozen engines at the salt-free challenges -/

section Frozen

variable {nF H L B : ℕ}

/-- Salt tapes holding the default salt everywhere. -/
def salts0 : HidingSalts where
  stage1 _ _ := default
  stage2 _ _ := default
  quotient _ _ := default
  fri _ _ _ := default

/-- The challenges of the salt-free stream prefix of `dummy` on the stream `ω`. -/
def chal0 (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (cl : ByteZk.Claims)
    (ω : Fin B → Digest) : RunChal :=
  chalOfPair (streamPrefix pk fuel dummy salts0 cl ω)

/-- The engine `b` frozen at `c`, with the absorbed values of `a` at `c`. -/
def frzAlg (a b : HidingAlg) (c : RunChal) : HidingAlg :=
  freezeAlg b c (a.accs c.stark.beta c.stark.gamma) (a.opened c.stark)
    (a.finalPoly c.stark c.sched c.betas)

/-- The memoized prover on `frzAlg a b c` and the salt tapes of `σ`. -/
def frzCode (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (a b : HidingAlg) (c : RunChal)
    (σ : SaltRnd nF H L) : OracleComp ByteAns Wire.ZkShardProof :=
  hidingSingleProofMOWith pk (frzAlg a b c) (saltsOf σ) s.1 fuel s.2

/-- The programmed run of `frzCode` on the stream `ω`. -/
def frzRun (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (a b : HidingAlg) (c : RunChal)
    (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Wire.ZkShardProof × Log ByteAns :=
  progRun (frzCode pk fuel s a b c σ) [] (List.ofFn ω)

/-- The challenge prefix of the programmed run of `frzCode`. -/
def frzPre (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (a b : HidingAlg) (c : RunChal)
    (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) :=
  (progRun (chalPrefixMO (frzAlg a b c) (saltsOf σ) pk s.1 fuel) [] (List.ofFn ω)).1

/-- **The opened salts are read where the rows agree.** For every challenge prefix carrying the
STARK challenges and the query indices of `c`, the salts that the prover on `b` frozen at `c`
opens are the same on any two salt tables that agree at every coordinate where the frozen rows of
`a` and `b` agree (`treeCode`). -/
def OpenedAgree (pk : ProvingKey) (a b : HidingAlg) (c : RunChal) (nF H L : ℕ) : Prop :=
  ∀ pre : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)),
    pre.1.1.ch = c.stark → pre.2.1.indices = c.indices →
    ∀ σ σ' : SaltRnd nF H L,
      (∀ k, treeCode a c k = treeCode b c k → saltAt σ k = saltAt σ' k) →
      saltPartAt pk (frzAlg a b c) (saltsOf σ) pre = saltPartAt pk (frzAlg a b c) (saltsOf σ') pre

theorem gen_logs (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (a x₁ x₂ : HidingAlg) (c₀ : RunChal)
    (σ₁ σ₂ : SaltRnd nF H L) (ω : Fin B → Digest)
    (hG : GenOk pk x₁ x₂ c₀ (a.opened c₀.stark) nF H L)
    (hf₁ : ProgFresh (frzCode pk fuel s a x₁ c₀ σ₁) [] (List.ofFn ω))
    (hf₂ : ProgFresh (frzCode pk fuel s a x₂ c₀ σ₂) [] (List.ofFn ω)) :
    List.Forall₂ (GenE saltLeafKey (treeCode x₁ c₀) (treeCode x₂ c₀) (saltAt σ₁) (saltAt σ₂))
      (frzRun pk fuel s a x₁ c₀ σ₁ ω).2 (frzRun pk fuel s a x₂ c₀ σ₂ ω).2 := by
  obtain ⟨-, ⟨t₁, t₂, e₁, e₂, h⟩, -⟩ := gen_progRun pk x₁ x₂ c₀ _ _ _ σ₁ σ₂ hG s.1 fuel s.2
    [] [] (List.ofFn ω) hf₁ hf₂
  unfold frzRun frzCode frzAlg
  rw [e₁, e₂]
  exact h

theorem gen_res (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (a x : HidingAlg) (c₀ : RunChal)
    (σ₁ σ₂ : SaltRnd nF H L) (ω : Fin B → Digest)
    (hG : GenOk pk x x c₀ (a.opened c₀.stark) nF H L)
    (hf₁ : ProgFresh (frzCode pk fuel s a x c₀ σ₁) [] (List.ofFn ω))
    (hf₂ : ProgFresh (frzCode pk fuel s a x c₀ σ₂) [] (List.ofFn ω)) :
    ResG pk (frzAlg a x c₀) (frzAlg a x c₀) (saltsOf σ₁) (saltsOf σ₂)
      (frzPre pk fuel s a x c₀ σ₁ ω) (frzRun pk fuel s a x c₀ σ₁ ω).1
      (frzRun pk fuel s a x c₀ σ₂ ω).1 :=
  (gen_progRun pk x x c₀ _ _ _ σ₁ σ₂ hG s.1 fuel s.2 [] [] (List.ofFn ω) hf₁ hf₂).1

end Frozen

/-! ## The runs on a good table -/

section Runs

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **On a good table the real and the layout run are runs of the frozen engines.** The layout
engine is `b`, the layout of the honest view at the salt-free challenges `c₀`; the real and the
layout log are those of `a°`, `b°`; the layout bytes encode the proof of `b°`, whose challenge
prefix carries the STARK challenges and the query indices of `c₀`, and whose algebraic part is
`pub cl c₀ v`. -/
theorem frozen_runs (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (s : KStmt) (wt : WitBG n w P)
    (hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt)
    (hobsR : ∀ r c v, ObsEmptyEq pk (algOf wt r) (lay s.1 c v))
    (hobsD : ∀ c v, ObsEmptyEq pk dummy (lay s.1 c v))
    (hrep : LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt)
    (r : Rand C₀ WR) (ω : Fin B → Digest) (c₀ : RunChal) (hc₀ : chal0 pk fuel dummy s.1 ω = c₀)
    (b : HidingAlg) (hb : lay s.1 c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r) = b)
    (σ : SaltRnd nF H L) (hG : GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σ ω) :
    (realRun C₀ pk fuel algOf s wt r σ ω).2 =
        (frzRun pk fuel s (algOf wt r) (algOf wt r) c₀ σ ω).2 ∧
      layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω =
        (Wire.encodeZkSingle (frzRun pk fuel s (algOf wt r) b c₀ σ ω).1,
          (frzRun pk fuel s (algOf wt r) b c₀ σ ω).2) ∧
      ProgFresh (frzCode pk fuel s (algOf wt r) (algOf wt r) c₀ σ) [] (List.ofFn ω) ∧
      ProgFresh (frzCode pk fuel s (algOf wt r) b c₀ σ) [] (List.ofFn ω) ∧
      (frzPre pk fuel s (algOf wt r) b c₀ σ ω).1.1.ch = c₀.stark ∧
      (frzPre pk fuel s (algOf wt r) b c₀ σ ω).2.1.indices = c₀.indices ∧
      algPartOf (frzRun pk fuel s (algOf wt r) b c₀ σ ω).1 =
        pub s.1 c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r) := by
  obtain ⟨-, -, hlayo, hab, hdb⟩ := hprem
  have fd := progFresh_proofMO_of_code pk fuel s dummy (saltsOf σ) hG.2.1
  have hsc : streamChal pk fuel dummy s.1 σ ω = c₀ :=
    (streamChal_eq_streamPrefix pk fuel dummy salts0 s.1 σ ω
      (progFresh_chalPrefix_of_proofMO pk dummy (saltsOf σ) s.1 fuel s.2 fd)).trans hc₀
  have hbl : layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω = b := by
    unfold layAlg
    rw [hsc, hb]
  have fa := progFresh_proofMO_of_code pk fuel s (algOf wt r) (saltsOf σ) hG.1
  have fb : ProgFresh (hidingSingleProofMOWith pk b (saltsOf σ) s.1 fuel s.2) []
      (List.ofFn ω) := by
    have h3 := hG.2.2
    rw [hbl] at h3
    exact progFresh_proofMO_of_code pk fuel s b (saltsOf σ) h3
  obtain ⟨hshab, hdab⟩ := hab r c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  obtain ⟨hshdb, hddb⟩ := hdb c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  have oa := hobsR r c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  have od := hobsD c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
  have hrc := hrep c₀ r
  have alb := hlayo c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r)
    (logOracle (progRun (hidingSingleProofMOWith pk b (saltsOf σ) s.1 fuel s.2) []
      (List.ofFn ω)).2) (saltsOf σ)
  rw [hb] at hshab hdab hshdb hddb oa od hrc alb
  have cd := (streamChal_eq_memo pk fuel dummy s σ ω).trans hsc
  have cb := (chal_eq_of_fresh pk hddb hshdb od (saltsOf σ) s fuel _ fd fb).symm.trans cd
  have ca := (chal_eq_of_fresh pk hdab hshab oa (saltsOf σ) s fuel _ fa fb).trans cb
  have pa := (runChalOf_progRun_proofMO pk (algOf wt r) (saltsOf σ) s.1 fuel s.2 []
    (List.ofFn ω)).symm.trans ca
  have pb := (runChalOf_progRun_proofMO pk b (saltsOf σ) s.1 fuel s.2 []
    (List.ofFn ω)).symm.trans cb
  have hA : b.accs c₀.stark.beta c₀.stark.gamma =
      (algOf wt r).accs c₀.stark.beta c₀.stark.gamma := (congrArg AlgPart.accs hrc).symm
  have hO : b.opened c₀.stark = (algOf wt r).opened c₀.stark :=
    (congrArg AlgPart.opened hrc).symm
  have hF : b.finalPoly c₀.stark c₀.sched c₀.betas =
      (algOf wt r).finalPoly c₀.stark c₀.sched c₀.betas :=
    (congrArg AlgPart.finalPoly hrc).symm
  have ea := progEq_proofMO_freeze pk (algOf wt r) (saltsOf σ) s.1 fuel s.2 [] (List.ofFn ω) c₀
    _ _ _ pa rfl rfl rfl
  have eb := progEq_proofMO_freeze pk b (saltsOf σ) s.1 fuel s.2 [] (List.ofFn ω) c₀ _ _ _ pb
    hA hO hF
  have ep := progEq_chalPrefixMO_freeze pk b (saltsOf σ) s.1 fuel [] (List.ofFn ω) c₀ _ _ _ pb
    hA hO hF
  have hpre : chalOfPair ((frzPre pk fuel s (algOf wt r) b c₀ σ ω).1.1,
      (frzPre pk fuel s (algOf wt r) b c₀ σ ω).2.1) = c₀ := by
    unfold frzPre frzAlg
    rw [ep.1]
    exact pb
  refine ⟨?_, ?_, ea.2.2.2 fa, eb.2.2.2 fb, congrArg RunChal.stark hpre,
    congrArg RunChal.indices hpre, ?_⟩
  · unfold realRun frzRun frzCode frzAlg
    rw [progRun_codeK, ea.1]
  · unfold layRun frzRun frzCode frzAlg
    rw [hbl, progRun_codeK, proofK_progRun, eb.1]
  · have h7 := alb cb
    rw [proofK_progRun] at h7
    unfold frzRun frzCode frzAlg
    rw [eb.1]
    exact h7

theorem card_saltCoord_le (K : Finset (SaltCoord nF H L)) : K.card ≤ (nF + 3) * H * L := by
  refine K.card_le_univ.trans (le_of_eq ?_)
  simp only [SaltCoord, Fintype.card_prod, Fintype.card_fin, mul_assoc]

/-- **The structural half of `HiddenUnhit`** at the middle log `agreeLogP`, the hidden keys
`hidP₁`, `hidP₂` and the good event `GoodP`, with the leaf predicate `SaltLeaf` and
`U = (nF + 3) · H · L`. -/
theorem saltIdealP_agree (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (hrep : ∀ s wt, Rel s wt → LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt)
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ s wt, Rel s wt → ∀ r c,
      GenOk pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hopen : ∀ s wt, Rel s wt → ∀ r c,
      OpenedAgree pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c nF H L) :
    SaltIdealP (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec V
      lay pub
      (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay) ((nF + 3) * H * L) SaltLeaf := by
  classical
  intro s wt hprem r ω
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, chal0 pk fuel dummy s.1 ω = c₀ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, lay s.1 c₀ (viewAtP C₀ NumOf toC dec V s.1 wt c₀ r) = b := ⟨_, rfl⟩
  have hgo := hgen s wt hprem.1 r c₀
  have hop := hopen s wt hprem.1 r c₀
  rw [hb] at hgo hop
  have hfr := frozen_runs (nF := nF) (H := H) (L := L) C₀ NumOf Rel pk fuel algOf dummy toC dec V
    lay pub s wt hprem (fun r' => hobsR wt r' s.1) (hobsD s.1) (hrep s wt hprem.1) r ω c₀ hc₀ b hb
  refine ⟨Finset.univ.filter fun k => treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k,
    card_saltCoord_le _, fun σ τ hg hg' => ?_⟩
  have hK : ∀ k, treeCode (algOf wt r) c₀ k = treeCode b c₀ k →
      saltAt σ k = saltAt (mixOn (Finset.univ.filter fun k =>
        treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k) σ τ) k := by
    intro k hk
    obtain ⟨t, h, j⟩ := k
    have hn : (t, h, j) ∉ Finset.univ.filter fun k =>
        treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact hk
    simp only [saltAt, mixOn, hn, ↓reduceIte]
  obtain ⟨r1, l1, fa1, fb1, ch1, ix1, al1⟩ := hfr σ hg
  obtain ⟨r2, l2, fa2, fb2, -, -, al2⟩ := hfr _ hg'
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [l1, l2]
    have hres := gen_res pk fuel s (algOf wt r) b c₀ σ _ ω hgo.right fb1 fb2
    exact congrArg Wire.encodeZkSingle (hres.1 (al1.trans al2.symm)
      (hres.2.1.trans ((hop _ ch1 ix1 σ _ hK).trans hres.2.2.symm)))
  · unfold agreeLogP
    rw [r1, l1, r2, l2]
    exact agreeLog_four saltLeafKey_inj hK
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ σ _ ω hgo.left fa1 fa2)
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ σ _ ω hgo fa1 fb2)
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ _ σ ω hgo fa2 fb1)
      (gen_logs pk fuel s (algOf wt r) _ _ c₀ σ _ ω hgo.right fb1 fb2)
  · have G5 := gen_logs pk fuel s (algOf wt r) _ _ c₀ σ σ ω hgo fa1 fb1
    have hmem : ∀ k : SaltCoord nF H L, treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k →
        k ∈ Finset.univ.filter fun k => treeCode (algOf wt r) c₀ k ≠ treeCode b c₀ k :=
      fun k hk => by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk
    rcases hx with ⟨-, hx, hn⟩ | ⟨-, hx, hn⟩
    · unfold agreeLogP at hn
      rw [r1, l1] at hn
      rw [r1] at hx
      obtain ⟨k, hk, rfl⟩ := hidden_left G5 hx hn
      exact ⟨k, hmem k hk, saltLeaf_saltLeafKey _ _ _⟩
    · unfold agreeLogP at hn
      rw [r1, l1] at hn
      rw [l1] at hx
      obtain ⟨k, hk, rfl⟩ := hidden_right G5 hx hn
      exact ⟨k, hmem k hk, saltLeaf_saltLeafKey _ _ _⟩

/-- **`HiddenUnhit` at the form of `nizk_hidingSingle_disch`**: at the middle log `agreeLogP` and
the hidden keys `hidP₁`, `hidP₂`, with the loss `hiddenLoss Q2 Mlog ((nF + 3) · H · L)` plus
twice the freshness losses of the real, the dummy and the layout run, `Mlog` a query bound of the
real code. Besides freshness, the hypotheses are the interface of the concrete maps: the layout
reproduces the honest algebraic part (`LayReproducesP`), opened claims and final polynomials are
empty together (`ObsEmptyEq`), the frozen trees of the honest part and its layout have equal
dimensions fitting the salt table (`GenOk`), and the opened salts are read where their rows agree
(`OpenedAgree`). -/
theorem hiddenUnhit_agree (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {Q2 Mlog : ℕ} {εr εd εl : ℝ}
    (hrep : ∀ s wt, Rel s wt → LayReproducesP C₀ NumOf pk algOf toC dec V lay s.1 wt)
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ s wt, Rel s wt → ∀ r c,
      GenOk pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hopen : ∀ s wt, Rel s wt → ∀ r c,
      OpenedAgree pk (algOf wt r) (lay s.1 c (viewAtP C₀ NumOf toC dec V s.1 wt c r)) c nF H L)
    (hq : ∀ s wt r (σ : SaltRnd nF H L),
      (codeK pk fuel s (algOf wt r) (saltsOf σ)).QueryBound Mlog)
    (hr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl) :
    HiddenUnhit (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec
      V lay pub (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay) Q2
      (hiddenLoss Q2 Mlog ((nF + 3) * H * L) + 2 * (εr + εd + εl)) :=
  hiddenUnhit_agree_of_saltIdeal C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub SaltLeaf
    saltLeaf_unique (saltIdealP_agree C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub hrep
      hobsR hobsD hgen hopen) hq hr hd hl

end Runs

end Cryptix.CertiFRI.Zk.WholeProof
