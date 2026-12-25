import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoResidRun
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoSkelProver

/-!
# Fresh runs agree outside the keys they do not share

`FreshAgreeK` for the keyed prover, with the middle log `agreeLogK` (the entries the real and the
layout run share, position by position) and the hidden keys `hidK₁`, `hidK₂` (the keys of each
run outside that middle log, when all three runs are fresh).

* The logs: a fresh run's keys are distinct (`nodupKeys_progRun`), and the shared entries form a
  sublist of both logs (`agreeLog_sublist_left`, `_right`), so each log agrees with the middle log
  outside its own unshared keys.
* The bytes: the dummy, real and layout runs have the same skeleton (`skel_chalPrefixMO`,
  `skel_hidingSingleProofMOWith`), so fresh runs draw the same challenges, which are the stream
  challenges `c` of the dummy run (`runChalOf_progRun_proofMO`, `streamChal_eq_memo`); the layout
  opens `pub c v` (`LayOpensK`) and the real proof realizes `pub c v` (`AlgRealizesRunK`), so the
  proofs have the same algebraic part, hence are equal.

`freshAgreeK_holds` takes, besides the premises, that the opened values and final polynomials
are empty on both sides or on neither (`ObsEmptyEq`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## Logs -/

section Logs

/-- The entries two logs share at the same position. -/
def agreeLog (l₁ l₂ : Log ByteAns) : Log ByteAns :=
  (l₁.zip l₂).filterMap fun p => if p.1 = p.2 then some p.1 else none

theorem agreeLog_sublist_left : ∀ l₁ l₂ : Log ByteAns, (agreeLog l₁ l₂).Sublist l₁
  | [], _ => by simp [agreeLog]
  | _ :: _, [] => by simp [agreeLog]
  | e₁ :: l₁, e₂ :: l₂ => by
    have ih := agreeLog_sublist_left l₁ l₂
    unfold agreeLog at ih ⊢
    rw [List.zip_cons_cons, List.filterMap_cons]
    split_ifs with h
    · exact ih.cons_cons _
    · exact ih.cons _

theorem agreeLog_sublist_right : ∀ l₁ l₂ : Log ByteAns, (agreeLog l₁ l₂).Sublist l₂
  | [], _ => by simp [agreeLog]
  | _ :: _, [] => by simp [agreeLog]
  | e₁ :: l₁, e₂ :: l₂ => by
    have ih := agreeLog_sublist_right l₁ l₂
    unfold agreeLog at ih ⊢
    rw [List.zip_cons_cons, List.filterMap_cons]
    split_ifs with h
    · have h' : e₁ = e₂ := h
      subst h'
      exact ih.cons_cons _
    · exact ih.cons _

/-- A fresh programmed run keeps the keys of its log distinct. -/
theorem nodupKeys_progRun {α : Type} :
    ∀ (c : OracleComp ByteAns α) (l : Log ByteAns) (ω : List Digest), ProgFresh c l ω →
      l.NodupKeys → (progRun c l ω).2.NodupKeys
  | .pure _, _, _, _, hl => hl
  | .queryBind x k, l, ω, hf, hl => by
    rw [progRun_queryBind_fresh' hf.1]
    exact nodupKeys_progRun _ _ _ hf.2 (nodupKeys_concat _ hl hf.1)

/-- Outside its unshared keys, a log with distinct keys reads as the shared entries. -/
theorem dlookup_agree {l₁ M : Log ByteAns} (hl : l₁.NodupKeys) (hs : M.Sublist l₁)
    {x : DomainSep.KeyedInput} (hx : ¬ (x ∈ l₁.keys ∧ x ∉ M.keys)) :
    l₁.dlookup x = M.dlookup x := by
  by_cases hm : x ∈ M.keys
  · obtain ⟨y, hy⟩ := List.mem_keys.mp hm
    rw [Option.mem_def.mp (List.mem_dlookup hl (hs.subset hy)),
      Option.mem_def.mp (List.mem_dlookup (hl.sublist hs) hy)]
  · have h1 : x ∉ l₁.keys := fun h => hx ⟨h, hm⟩
    rw [List.dlookup_eq_none.mpr h1, List.dlookup_eq_none.mpr hm]

end Logs

/-! ## Freshness of the parts -/

section Parts

theorem progFresh_proofMO_of_code (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (x : HidingAlg)
    (salts : HidingSalts) {l : Log ByteAns} {ω : List Digest}
    (h : ProgFresh (codeK pk fuel s x salts) l ω) :
    ProgFresh (hidingSingleProofMOWith pk x salts s.1 fuel s.2) l ω := by
  unfold codeK HidingProverKeyed.hidingSingleProveMOWith at h
  exact ((progFresh_bind_iff _ _ _ _).1 h).1

theorem progFresh_chalPrefix_of_proofMO (pk : ProvingKey) (x : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (fuel : ℕ) (fx : NodeTable) {l : Log ByteAns} {ω : List Digest}
    (h : ProgFresh (hidingSingleProofMOWith pk x salts cl fuel fx) l ω) :
    ProgFresh (chalPrefixMO x salts pk cl fuel) l ω := by
  simp only [hidingSingleProofMOWith, chalPrefixMO, progFresh_bind_iff, progFresh_pure] at h ⊢
  exact ⟨h.1, h.2.1, trivial⟩

theorem proofK_progRun (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (x : HidingAlg)
    (salts : HidingSalts) (l : Log ByteAns) (ω : List Digest) :
    proofK (logOracle (progRun (hidingSingleProofMOWith pk x salts s.1 fuel s.2) l ω).2) pk fuel
        s x salts = (progRun (hidingSingleProofMOWith pk x salts s.1 fuel s.2) l ω).1 :=
  (progRun_fst_eq_run _ l ω (fun _ => default)).symm

/-- **Fresh runs of two engines of the same skeleton draw the same challenges.** -/
theorem chal_eq_of_fresh (pk : ProvingKey) {a b : HidingAlg} (hd : SameDimsK pk a b)
    (hsh : ClaimShapeEq pk a b) (he : ObsEmptyEq pk a b) (salts : HidingSalts) (s : KStmt)
    (fuel : ℕ) (ω : List Digest)
    (ha : ProgFresh (hidingSingleProofMOWith pk a salts s.1 fuel s.2) [] ω)
    (hb : ProgFresh (hidingSingleProofMOWith pk b salts s.1 fuel s.2) [] ω) :
    runChalOf (logOracle (progRun (hidingSingleProofMOWith pk a salts s.1 fuel s.2) [] ω).2)
        pk a salts s.1 fuel =
      runChalOf (logOracle (progRun (hidingSingleProofMOWith pk b salts s.1 fuel s.2) [] ω).2)
        pk b salts s.1 fuel := by
  rw [runChalOf_progRun_proofMO, runChalOf_progRun_proofMO]
  obtain ⟨hr, -, -⟩ := Skel.progRun (skel_chalPrefixMO pk hd hsh he salts s.1 fuel) [] [] ω
    (progFresh_chalPrefix_of_proofMO pk a salts s.1 fuel s.2 ha)
    (progFresh_chalPrefix_of_proofMO pk b salts s.1 fuel s.2 hb)
  obtain ⟨h1, h2, h3⟩ := hr.chal_eq
  have hidx := hr.2.2.2.2.2.2.2.1
  simp only [chalOfPair, h1, h2, h3, hidx]

end Parts

/-! ## The agreement -/

section Agree

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- All three stream runs are fresh. -/
def GoodK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Prop :=
  ProgFresh (wholeProve C pk fuel algOf nF H L s wt (r, σ)) [] (List.ofFn ω) ∧
    ProgFresh (codeK pk fuel s dummy (saltsOf σ)) [] (List.ofFn ω) ∧
    ProgFresh (codeK pk fuel s (layAlgK C pk fuel dummy toC dec V lay s wt r σ ω)
      (saltsOf σ)) [] (List.ofFn ω)

/-- The middle log: the entries the real and the layout run share. -/
noncomputable def agreeLogK (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Log ByteAns :=
  agreeLog (realRunK C pk fuel algOf s wt r σ ω).2
    (layRunK C pk fuel dummy toC dec V lay s wt r σ ω).2

/-- The hidden keys of the real run: its keys outside the middle log, when all runs are fresh. -/
def hidK₁ (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) (x : DomainSep.KeyedInput) :
    Prop :=
  GoodK C pk fuel algOf dummy toC dec V lay s wt r σ ω ∧
    x ∈ (realRunK C pk fuel algOf s wt r σ ω).2.keys ∧
    x ∉ (agreeLogK C pk fuel algOf dummy toC dec V lay s wt r σ ω).keys

/-- The hidden keys of the layout run. -/
def hidK₂ (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (s : KStmt) (wt : WitBG n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) (x : DomainSep.KeyedInput) :
    Prop :=
  GoodK C pk fuel algOf dummy toC dec V lay s wt r σ ω ∧
    x ∈ (layRunK C pk fuel dummy toC dec V lay s wt r σ ω).2.keys ∧
    x ∉ (agreeLogK C pk fuel algOf dummy toC dec V lay s wt r σ ω).keys

/-- **`FreshAgreeK`** at the middle log `agreeLogK` and the hidden keys `hidK₁`, `hidK₂`, for
engines whose opened values and final polynomials are empty together. -/
theorem freshAgreeK_holds (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (hobs : ∀ s wt, Rel s wt →
      (∀ r c v, ObsEmptyEq pk (algOf wt r) (lay c v)) ∧ ∀ c v, ObsEmptyEq pk dummy (lay c v)) :
    FreshAgreeK (nF := nF) (H := H) (L := L) (B := B) Rel C pk fuel algOf dummy toC dec V lay
      pub (agreeLogK C pk fuel algOf dummy toC dec V lay)
      (hidK₁ C pk fuel algOf dummy toC dec V lay) (hidK₂ C pk fuel algOf dummy toC dec V lay) := by
  intro s wt hprem r σ ω hfr hfd hfl
  obtain ⟨hrel, hreal, hlayo, hab, hdb⟩ := hprem
  obtain ⟨hoa, hod⟩ := hobs s wt hrel
  set c := streamChal pk fuel dummy s.1 σ ω with hc
  set v := viewAt C toC dec V wt c r with hv
  set a := algOf wt r with ha
  set b := lay c v with hb
  have hbl : layAlgK C pk fuel dummy toC dec V lay s wt r σ ω = b := rfl
  rw [hbl] at hfl
  have fa := progFresh_proofMO_of_code pk fuel s a (saltsOf σ) hfr
  have fd := progFresh_proofMO_of_code pk fuel s dummy (saltsOf σ) hfd
  have fb := progFresh_proofMO_of_code pk fuel s b (saltsOf σ) hfl
  obtain ⟨hshab, hdab⟩ := hab r c v
  obtain ⟨hshdb, hddb⟩ := hdb c v
  -- the challenges
  have cd : runChalOf (logOracle (progRun (hidingSingleProofMOWith pk dummy (saltsOf σ) s.1 fuel
      s.2) [] (List.ofFn ω)).2) pk dummy (saltsOf σ) s.1 fuel = c :=
    streamChal_eq_memo pk fuel dummy s σ ω
  have cb : runChalOf (logOracle (progRun (hidingSingleProofMOWith pk b (saltsOf σ) s.1 fuel
      s.2) [] (List.ofFn ω)).2) pk b (saltsOf σ) s.1 fuel = c :=
    (chal_eq_of_fresh pk hddb hshdb (hod c v) (saltsOf σ) s fuel _ fd fb).symm.trans cd
  have ca : runChalOf (logOracle (progRun (hidingSingleProofMOWith pk a (saltsOf σ) s.1 fuel
      s.2) [] (List.ofFn ω)).2) pk a (saltsOf σ) s.1 fuel = c :=
    (chal_eq_of_fresh pk hdab hshab (hoa r c v) (saltsOf σ) s fuel _ fa fb).trans cb
  -- the algebraic parts and the proofs
  have alb := hlayo c v _ (saltsOf σ) cb
  have ala := hreal r (logOracle (progRun (hidingSingleProofMOWith pk a (saltsOf σ) s.1 fuel
    s.2) [] (List.ofFn ω)).2) (saltsOf σ)
  rw [ca] at ala
  rw [proofK_progRun] at alb ala
  obtain ⟨hres, -, -⟩ := Skel.progRun (skel_hidingSingleProofMOWith pk hdab hshab (hoa r c v)
    (saltsOf σ) s.1 fuel s.2) [] [] (List.ofFn ω) fa fb
  have hpf := hres (ala.trans alb.symm)
  -- the logs
  have nd₁ := nodupKeys_progRun _ [] _ hfr List.nodupKeys_nil
  have nd₂ := nodupKeys_progRun _ [] _ hfl List.nodupKeys_nil
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · show (progRun (codeK pk fuel s a (saltsOf σ)) [] (List.ofFn ω)).1 =
      (progRun (codeK pk fuel s b (saltsOf σ)) [] (List.ofFn ω)).1
    rw [progRun_codeK, progRun_codeK, proofK_progRun, proofK_progRun, hpf]
  · exact dlookup_agree nd₁ (agreeLog_sublist_left _ _) fun h => hx ⟨⟨hfr, hfd, hfl⟩, h⟩
  · exact dlookup_agree nd₂ (agreeLog_sublist_right _ _) fun h => hx ⟨⟨hfr, hfd, hfl⟩, h⟩

end Agree

end Cryptix.CertiFRI.Zk.WholeProof
