import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls

/-! # Coordinates of the two saved lookup challenges

The caller alternates β and γ loads but writes two adjacent arrays. The
first five words are the coordinates of β, followed by the five of γ.
Both arrays agree with the beginning of the verifier's lookup publics
for every choice of the entering and leaving accumulators.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open NextRestart (Mem cell handle)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp i n : Nat} {c : V7Challenger} {x y : GoldilocksExt5}

namespace LookupLimbs

private def write (src dst i : Nat) :=
  emitLoadAbs src ++ ([insExt5GetLimb i] ++ emitStoreR0Abs (dst+i))

private def pair (i : Nat) := write Hop3ProdRam.beta Hop3ProdRam.betaC i ++
  write Hop3ProdRam.gamma Hop3ProdRam.gammaC i

private def pairs : Nat → List VmInstr
  | 0 => []
  | j+1 => pairs j ++ pair j

def main := pairs 5

theorem main_length : main.length = 90 := by rfl

end LookupLimbs

def ProductionRom.checkLookupLimbs (prog : Array VmInstr) : Bool :=
  ProductionRom.checkLookupCalls prog && checkAt prog 7519 LookupLimbs.main

namespace LookupLimbs

/-- The application uses coordinates embedded as extension cells. -/
structure Slots (m : Mem) (x y : GoldilocksExt5) : Prop where
  beta : ∀ j : Fin 5, m (Hop3ProdRam.betaC+j.val) = GoldilocksExt5.embed (ext5GetLimb x j.val)
  gamma : ∀ j : Fin 5, m (Hop3ProdRam.gammaC+j.val) = GoldilocksExt5.embed (ext5GetLimb y j.val)

/-- The stored coordinates are the same ten fields expected by the
verifier for these two challenges. -/
theorem Slots.publics {m : Mem} (slots : Slots m x y) (acc nextAcc : GoldilocksExt5) :
    let values := lookupPublics (F := Goldilocks) x y acc nextAcc
    (∀ j : Fin 5, m (Hop3ProdRam.betaC+j.val) = values.getD j.val 0) ∧
    (∀ j : Fin 5, m (Hop3ProdRam.gammaC+j.val) = values.getD (5+j.val) 0) := by
  constructor
  · intro j
    rw [slots.beta j]
    fin_cases j <;> rfl
  · intro j
    rw [slots.gamma j]
    fin_cases j <;> rfl

/-- The only writes are the ten coordinates at 2694 through 2703. -/
def frame (a : Nat) : Prop := a < Hop3ProdRam.betaC ∨ Hop3ProdRam.gammaC+5 ≤ a

private def outside (n a : Nat) : Prop :=
  ¬ (Hop3ProdRam.betaC ≤ a ∧ a < Hop3ProdRam.betaC+n) ∧
  ¬ (Hop3ProdRam.gammaC ≤ a ∧ a < Hop3ProdRam.gammaC+n)

private def value (x : GoldilocksExt5) (i : Nat) := GoldilocksExt5.embed (ext5GetLimb x i)

private structure Prefix (s u : Mem) (n : Nat) : Prop where
  beta : ∀ i, i < n → u (Hop3ProdRam.betaC+i) = value (s Hop3ProdRam.beta) i
  gamma : ∀ i, i < n → u (Hop3ProdRam.gammaC+i) = value (s Hop3ProdRam.gamma) i
  same : MemAgreeOn (outside n) s u

private theorem exec_write {src dst : Nat} (srcOrd : src < Goldilocks.order)
    (dstOrd : dst+i < Goldilocks.order) (lim : i < 5)
    (code : CodeAt prog pc (write src dst i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+9) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (dst+i) (value (s.mem src) i)) := by
  obtain ⟨load,rest⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨get,save⟩ := codeAt_split rest (n := 1) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_emitLoadAbs srcOrd load f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ :=
    exec_ext5GetLimb i lim (codeAt_head get) g t pt trivial rt
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs dstOrd save j u pu trivial ru
  exact ⟨k,v,by omega,by omega,pv,by rw [ev,eu,et]; rfl,rv⟩

private def update (m : Mem) (i : Nat) :=
  memWrite (memWrite m (Hop3ProdRam.betaC+i) (value (m Hop3ProdRam.beta) i))
    (Hop3ProdRam.gammaC+i) (value (m Hop3ProdRam.gamma) i)

private theorem exec_pair (lim : i < 5) (code : CodeAt prog pc (pair i)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+18) (fun _ => True)
      (fun s u => u.mem = update s.mem i) := by
  obtain ⟨first,last⟩ := codeAt_split code (n := 9) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    exec_write (src := Hop3ProdRam.beta) (dst := Hop3ProdRam.betaC) (by decide)
      (by unfold Hop3ProdRam.betaC; rw [gl_order_val]; omega) lim first f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    exec_write (src := Hop3ProdRam.gamma) (dst := Hop3ProdRam.gammaC) (by decide)
      (by unfold Hop3ProdRam.gammaC; rw [gl_order_val]; omega) lim last g t pt trivial rt
  rw [mt,memWrite_ne (show Hop3ProdRam.gamma ≠ Hop3ProdRam.betaC+i by
    unfold Hop3ProdRam.gamma Hop3ProdRam.betaC; omega)] at mu
  exact ⟨j,u,hj.trans hg,ht.trans hu,pu,mu,ru⟩

private theorem Prefix.step {s t u : Mem} (h : Prefix s t n) (lim : n < 5)
    (written : u = update t n) : Prefix s u (n+1) := by
  have same (a : Nat) (hb : a ≠ Hop3ProdRam.betaC+n) (hg : a ≠ Hop3ProdRam.gammaC+n) :
      u a = t a := by rw [written,update,memWrite_ne hg,memWrite_ne hb]
  have x := h.same Hop3ProdRam.beta (by
    unfold outside Hop3ProdRam.beta Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega)
  have y := h.same Hop3ProdRam.gamma (by
    unfold outside Hop3ProdRam.gamma Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    by_cases eq : j = n
    · subst j
      rw [written,update,memWrite_ne (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega),
        memWrite_same,x]
    · rw [same _ (by omega) (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega)]
      exact h.beta _ (by omega)
  · intro j hj
    by_cases eq : j = n
    · subst j
      rw [written,update,memWrite_same,y]
    · rw [same _ (by unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC; omega) (by omega)]
      exact h.gamma _ (by omega)
  · intro a ha
    unfold outside at ha
    exact (same _ (by omega) (by omega)).trans (h.same _ (by unfold outside; omega))

private theorem exec_pairs (n : Nat) (lim : n ≤ 5) (code : CodeAt prog pc (pairs n)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(pairs n).length) (fun _ => True)
      (fun s u => Prefix s.mem u.mem n) := by
  induction n with
  | zero =>
    intro f s hp _ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨by simp,by simp,memAgreeOn_refl⟩,run⟩
  | succ n ih =>
    rw [pairs] at code ⊢
    intro f s hp _ run
    obtain ⟨g,t,hg,ht,pt,prev,rt⟩ :=
      ih (by omega) (codeAt_append_left code) f s hp trivial run
    obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
      exec_pair (i := n) (by omega) (codeAt_append_right code) g t pt trivial rt
    rw [List.length_append,← Nat.add_assoc]
    exact ⟨j,u,by omega,by omega,pu,prev.step (by omega) mu,ru⟩

/-- The checked 90 instructions write both coordinate vectors with the
first coefficient at offset zero. Both source cells survive the writes. -/
theorem exec_limbs (ok : ProductionRom.checkLookupLimbs prog = true) :
    ExecLeadsP prog pubIo memSize tape 7519 7609
      (fun s => s.mem Hop3ProdRam.beta = x ∧ s.mem Hop3ProdRam.gamma = y)
      (fun s u => Slots u.mem x y ∧ MemAgreeOn frame s.mem u.mem) := by
  have code := checkAt_iff.mp (Bool.and_eq_true_iff.mp ok).2
  change CodeAt prog 7519 (pairs 4 ++ pair 4) at code
  intro f s hp ⟨beta,gamma⟩ run
  obtain ⟨g,t,hg,ht,pt,prev,rt⟩ :=
    exec_pairs 4 (by decide) (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    exec_pair (i := 4) (by decide) (codeAt_append_right code) g t pt trivial rt
  have all := prev.step (by decide) mu
  refine ⟨j,u,by omega,by omega,pu,⟨⟨?_,?_⟩,?_⟩,ru⟩
  · intro i
    rw [← beta]
    exact all.beta i.val i.isLt
  · intro i
    rw [← gamma]
    exact all.gamma i.val i.isLt
  · intro a ha
    apply all.same
    unfold frame Hop3ProdRam.betaC Hop3ProdRam.gammaC at ha
    unfold outside Hop3ProdRam.betaC Hop3ProdRam.gammaC
    omega

/-- All live challenger fields, the call stack and the scalar fork are
outside the coordinate arrays. -/
theorem exec_clean (ok : ProductionRom.checkLookupLimbs prog = true) :
    ExecLeadsP prog pubIo memSize tape 7519 7609
      (fun s => s.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape s.mem c 3 ∧
        s.mem Hop3ProdRam.beta = x ∧ s.mem Hop3ProdRam.gamma = y)
      (fun s u => u.mem Ram.SP = cell sp ∧ NextRestart.AfterDraw tape u.mem c 3 ∧
        handle u.mem = handle s.mem ∧ u.mem Hop3ProdRam.beta = x ∧ u.mem Hop3ProdRam.gamma = y ∧
        Slots u.mem x y ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨stack,draw,beta,gamma⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨slots,same⟩,rt⟩ :=
    exec_limbs (x := x) (y := y) ok f s hp ⟨beta,gamma⟩ run
  refine ⟨g,t,hg,ht,pt,⟨(same _ (by unfold frame; decide)).trans stack,?_,?_,
    (same _ (by unfold frame; decide)).trans beta,(same _ (by unfold frame; decide)).trans gamma,
    slots,same⟩,rt⟩
  · apply NextRestart.keep_draw draw
    intro a _ upper
    exact same _ (.inl (by unfold Hop3ProdRam.betaC; omega))
  · unfold handle
    rw [same _ (by unfold frame; decide)]

theorem keep_stored {m u : Mem} {pins : Pins.Batch} (keep : MemAgreeOn frame m u)
    (table : Pins.Stored m pins) : Pins.Stored u pins := by
  apply Pins.keep_stored _ table
  intro a high
  exact keep _ (.inr (Nat.le_trans (by decide) high))

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.Slots.publics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Slots.publics

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.exec_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_limbs

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.exec_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_clean

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupLimbs.keep_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_stored

end LookupLimbs
end Cryptix.CertiWHIR.Exec.Hop3Rom
