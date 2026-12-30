import Cryptix.CertiWHIR.Hop4Air
import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Ext5AirSound

/-!
# Compositional Hoare-Logic Core for `WhirVerFsm` (`Cryptix.CertiWHIR.Hop4Air.runWhirVerFsm`)

Modular, low-RSS verification foundation for the deterministic `WhirVerFsm` (`op = 0..38`):
1. **`FsmLeads` & Loop Combinators:** Forward-execution Hoare triples over accepting
   `runWhirVerFsmFuel` traces, with bounded-counter and fuel-decreasing loop induction
   and subroutine call/return framing (`RA_L0`/`RA_L1`/`RA_L2`/`TMP_ST`).
2. **`PhaseSlice` & `checkPhaseSliceGo`:** Pure structural checker bridging concrete
   `WhirVerTables` slices to `table[st]? = some entry` without unfolding 2,000-entry arrays.
3. **One-Shot `fsmStep` Opcode Reductions (`op = 0..38`):** Uses top-down `↓reduceIte` dispatch
   on `entry.op = opK` so untaken branches (including `Blake2b.compress`) are never traversed,
   keeping elaboration `< 3 s` and Peak RSS `< 5 GiB`.
4. **Parameterized `H4MemLayout` (`maxQueries`):** Exact `h4m` RAM layout parameterized by
   `maxQueries` (`160` in current `WhirVerTables`, `256` with non-aliasing `LEAF_*` buffers).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. Goldilocks & `GoldilocksExt5` Arithmetic Helpers for `WhirVerFsm` -/

/-- Canonical `-1` in `Goldilocks` (`p - 1 = 18446744069414584320`). -/
def glNegOne : Goldilocks := Goldilocks.ofNat 18446744069414584320

/-- Extension basis element `X = [0, 1, 0, 0, 0]`. -/
def extX : GoldilocksExt5 :=
  ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Extension basis element `X^2 = [0, 0, 1, 0, 0]`. -/
def extX2 : GoldilocksExt5 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩

theorem gl_toZMod_negOne : glNegOne.toZMod = (-1 : ZMod Goldilocks.order) := by
  unfold glNegOne
  rw [toZMod_ofNat]
  decide

theorem gl_toNat_ofNat_lt {n : Nat} (hn : n < Goldilocks.order) :
    (Goldilocks.ofNat n).toNat = n := by
  have h := congrArg ZMod.val (toZMod_ofNat n)
  have hlt := Goldilocks.toNat_lt_order (Goldilocks.ofNat n)
  change ZMod.val (((Goldilocks.ofNat n).toNat : Nat) : ZMod Goldilocks.order) =
    ZMod.val (n : ZMod Goldilocks.order) at h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at h
  exact h

theorem gl_ofNat_toNat (x : Goldilocks) : Goldilocks.ofNat x.toNat = x := by
  apply toZMod_injective
  rw [toZMod_ofNat]
  unfold Goldilocks.toZMod Goldilocks.toNat
  simp

theorem gl_add_negOne_mul_self (a b : Goldilocks) :
    (a.add b).add (glNegOne.mul a) = b := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_mul, gl_toZMod_negOne]
  ring

theorem gl_add_zero (a : Goldilocks) : a.add Goldilocks.zero = a := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_zero, add_zero]

theorem gl_zero_add (a : Goldilocks) : Goldilocks.zero.add a = a := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_zero, zero_add]

theorem gl_mul_zero (a : Goldilocks) : a.mul Goldilocks.zero = Goldilocks.zero := by
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_zero, mul_zero]

theorem gl_zero_mul (a : Goldilocks) : Goldilocks.zero.mul a = Goldilocks.zero := by
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_zero, zero_mul]

theorem gl_one_mul (a : Goldilocks) : Goldilocks.one.mul a = a := by
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_one, one_mul]

theorem gl_mul_one (a : Goldilocks) : a.mul Goldilocks.one = a := by
  apply toZMod_injective
  rw [gl_toZMod_mul, gl_toZMod_one, mul_one]

theorem gl_ofNat_add (m n : Nat) :
    (Goldilocks.ofNat m).add (Goldilocks.ofNat n) = Goldilocks.ofNat (m + n) := by
  apply toZMod_injective
  rw [gl_toZMod_add, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast; rfl

theorem gl_ofNat_mul (m n : Nat) :
    (Goldilocks.ofNat m).mul (Goldilocks.ofNat n) = Goldilocks.ofNat (m * n) := by
  apply toZMod_injective
  rw [gl_toZMod_mul, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast; rfl

theorem gl_regLin_scale (k : Nat) (a : Goldilocks) :
    (a.add Goldilocks.zero).add ((Goldilocks.ofNat k).mul a) =
      (Goldilocks.ofNat (k + 1)).mul a := by
  apply toZMod_injective
  rw [gl_toZMod_add, gl_toZMod_add, gl_toZMod_zero, gl_toZMod_mul, gl_toZMod_mul,
    toZMod_ofNat, toZMod_ofNat]
  push_cast; ring

theorem gl_sub_eq_zero_iff (a b : Goldilocks) : a.sub b = Goldilocks.zero ↔ a = b := by
  constructor
  · intro h
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod h
    rw [gl_toZMod_sub, gl_toZMod_zero, sub_eq_zero] at hz
    exact hz
  · rintro rfl
    apply toZMod_injective
    rw [gl_toZMod_sub, gl_toZMod_zero, sub_self]

theorem ext5_add_negOne_mul (a b : GoldilocksExt5) :
    a.add ((GoldilocksExt5.embed glNegOne).mul b) = a.sub b := by
  apply toModel_injective
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_sub, toModel_embed, gl_toZMod_negOne]
  change a.toModel + (Fp5Model.embed (-1)) * b.toModel = a.toModel - b.toModel
  have h1 : Fp5Model.embed (-1 : ZMod Goldilocks.order) = -1 := by
    ext <;> simp [Fp5Model.embed]
  rw [h1]; ring

theorem ext5_add_one_mul (a b : GoldilocksExt5) :
    a.add ((GoldilocksExt5.embed Goldilocks.one).mul b) = a.add b := by
  apply toModel_injective
  rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_add, toModel_embed, gl_toZMod_one]
  have h1 : Fp5Model.embed (1 : ZMod Goldilocks.order) = 1 := rfl
  rw [h1, one_mul]

theorem ext5_sub_eq_zero_iff (a b : GoldilocksExt5) :
    a.sub b = GoldilocksExt5.zero ↔ a = b := by
  constructor
  · intro h
    apply toModel_injective
    have hz := congrArg GoldilocksExt5.toModel h
    rw [ext5_toModel_sub, ext5_toModel_zero, sub_eq_zero] at hz
    exact hz
  · rintro rfl
    apply toModel_injective
    rw [ext5_toModel_sub, ext5_toModel_zero, sub_self]

theorem ext5_mul_extX (a : Goldilocks) :
    (GoldilocksExt5.embed a).mul extX =
      ⟨Goldilocks.zero, a, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
  apply toModel_injective
  rw [ext5_toModel_mul, toModel_embed]
  ext <;> simp [GoldilocksExt5.toModel, extX, Fp5Model.embed, gl_toZMod_zero, gl_toZMod_one]

theorem ext5_mul_extX2 (a b : Goldilocks) :
    (⟨a, b, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ : GoldilocksExt5).mul extX2 =
      ⟨Goldilocks.zero, Goldilocks.zero, a, b, Goldilocks.zero⟩ := by
  apply toModel_injective
  rw [ext5_toModel_mul]
  ext <;> simp [GoldilocksExt5.toModel, extX2, gl_toZMod_zero, gl_toZMod_one]

theorem ext5_add_embed_extX (lo hi : Goldilocks) :
    (⟨Goldilocks.zero, hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ : GoldilocksExt5).add
      (GoldilocksExt5.embed lo) =
      ⟨lo, hi, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ := by
  apply toModel_injective
  rw [ext5_toModel_add, toModel_embed]
  ext <;> simp [GoldilocksExt5.toModel, Fp5Model.embed, gl_toZMod_zero]

theorem ext5_mul_inv_eq_one_imp_ne_zero {a b : GoldilocksExt5}
    (h : a.mul b = GoldilocksExt5.one) : b ≠ GoldilocksExt5.zero := by
  intro hb
  subst hb
  have hm := congrArg GoldilocksExt5.toModel h
  rw [ext5_toModel_mul, ext5_toModel_zero, ext5_toModel_one, mul_zero] at hm
  exact zero_ne_one hm

theorem ext5_mul_inv_eq_one_unique {a b : GoldilocksExt5}
    (h : a.mul b = GoldilocksExt5.one) : a = b⁻¹ := by
  apply toModel_injective
  have hm := congrArg GoldilocksExt5.toModel h
  rw [ext5_toModel_mul, ext5_toModel_one] at hm
  rw [GoldilocksExt5.toModel_inv]
  exact eq_inv_of_mul_eq_one_left hm

theorem gl_ne_zero_of_one : Goldilocks.one ≠ Goldilocks.zero := by
  intro h
  have hz := congrArg Goldilocks.toZMod h
  rw [gl_toZMod_one, gl_toZMod_zero] at hz
  exact one_ne_zero hz

/-! ## 2. RAM Update & Framing Predicates -/

/-- Functional RAM write at address `addr` with value `v`. -/
@[inline] def memWrite (m : Nat → GoldilocksExt5) (addr : Nat) (v : GoldilocksExt5) :
    Nat → GoldilocksExt5 :=
  fun a => if a == addr then v else m a

@[simp] theorem memWrite_eq (m : Nat → GoldilocksExt5) (addr : Nat) (v : GoldilocksExt5) :
    memWrite m addr v addr = v := by
  simp [memWrite]

@[simp] theorem memWrite_ne (m : Nat → GoldilocksExt5) {addr a : Nat} (hne : a ≠ addr)
    (v : GoldilocksExt5) :
    memWrite m addr v a = m a := by
  simp [memWrite, beq_false_of_ne hne]

/-- RAM preservation outside a modified region `Mod : Nat → Prop`. -/
def MemPreserved (Mod : Nat → Prop) (m0 m1 : Nat → GoldilocksExt5) : Prop :=
  ∀ a, ¬ Mod a → m1 a = m0 a

theorem memPreserved_refl (Mod : Nat → Prop) (m : Nat → GoldilocksExt5) :
    MemPreserved Mod m m := fun _ _ => rfl

theorem memPreserved_trans {Mod : Nat → Prop} {m0 m1 m2 : Nat → GoldilocksExt5}
    (h01 : MemPreserved Mod m0 m1) (h12 : MemPreserved Mod m1 m2) :
    MemPreserved Mod m0 m2 := fun a ha => (h12 a ha).trans (h01 a ha)

theorem memPreserved_mono {Mod1 Mod2 : Nat → Prop} {m0 m1 : Nat → GoldilocksExt5}
    (hsub : ∀ a, Mod1 a → Mod2 a) (h : MemPreserved Mod1 m0 m1) :
    MemPreserved Mod2 m0 m1 := fun a ha => h a (fun h1 => ha (hsub a h1))

theorem memPreserved_write {Mod : Nat → Prop} {m : Nat → GoldilocksExt5} {addr : Nat}
    (hmod : Mod addr) (v : GoldilocksExt5) :
    MemPreserved Mod m (memWrite m addr v) :=
  fun a ha => memWrite_ne m (fun heq => ha (by rwa [heq])) v

/-! ## 3. `PhaseSlice` & Executable Slice Checker (`checkPhaseSliceGo`) -/

@[simp] theorem phaseEntry_ofNat_op (op p0 p1 p2 nxt : Nat) :
    (PhaseEntry.ofNat op p0 p1 p2 nxt).op = op := rfl
@[simp] theorem phaseEntry_ofNat_p0 (op p0 p1 p2 nxt : Nat) :
    (PhaseEntry.ofNat op p0 p1 p2 nxt).p0 = Goldilocks.ofNat p0 := rfl
@[simp] theorem phaseEntry_ofNat_p1 (op p0 p1 p2 nxt : Nat) :
    (PhaseEntry.ofNat op p0 p1 p2 nxt).p1 = Goldilocks.ofNat p1 := rfl
@[simp] theorem phaseEntry_ofNat_p2 (op p0 p1 p2 nxt : Nat) :
    (PhaseEntry.ofNat op p0 p1 p2 nxt).p2 = Goldilocks.ofNat p2 := rfl
@[simp] theorem phaseEntry_ofNat_nxt (op p0 p1 p2 nxt : Nat) :
    (PhaseEntry.ofNat op p0 p1 p2 nxt).nxt = nxt := rfl

/-- `table` contains the contiguous instruction list `xs` starting at state `base`. -/
def PhaseSlice (table : Array PhaseEntry) (base : Nat) (xs : List PhaseEntry) : Prop :=
  ∀ (k : Nat) (hk : k < xs.length), table[base + k]? = some xs[k]

/-- Pure structurally-recursive slice checker for fast `decide` instantiation on `WhirVerTables`. -/
def checkPhaseSliceGo (table : Array PhaseEntry) (pos : Nat) : List PhaseEntry → Bool
  | [] => true
  | e :: rest => (table[pos]? == some e) && checkPhaseSliceGo table (pos + 1) rest

theorem phaseSlice_of_check {table : Array PhaseEntry} {base : Nat} {xs : List PhaseEntry}
    (h : checkPhaseSliceGo table base xs = true) : PhaseSlice table base xs := by
  induction xs generalizing base with
  | nil => intro k hk; cases hk
  | cons e rest ih =>
    simp only [checkPhaseSliceGo, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hrec := ih h.2 k' hk'
      rw [show base + (k' + 1) = (base + 1) + k' by omega]
      exact hrec

theorem phaseSlice_get {table : Array PhaseEntry} {base : Nat} {xs : List PhaseEntry}
    (h : PhaseSlice table base xs) (k : Nat) (hk : k < xs.length) :
    table[base + k]? = some xs[k] := h k hk

theorem phaseSlice_append_left {table : Array PhaseEntry} {base : Nat}
    {a b : List PhaseEntry} (h : PhaseSlice table base (a ++ b)) :
    PhaseSlice table base a := by
  intro k hk
  have h1 := h k (by simp; omega)
  simpa [List.getElem_append_left hk] using h1

theorem phaseSlice_append_right {table : Array PhaseEntry} {base : Nat}
    {a b : List PhaseEntry} (h : PhaseSlice table base (a ++ b)) :
    PhaseSlice table (base + a.length) b := by
  intro k hk
  have h1 := h (a.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  simpa [List.getElem_append_right (Nat.le_add_right a.length k)] using h1

/-! ## 4. `FsmLeads` Hoare-Logic Core, Loop Rules & Fail Trap -/

/-- Forward-execution Hoare triple for accepting `WhirVerFsm` runs (`runWhirVerFsmFuel = some true`):
whenever execution starting at `s.st = st0` with precondition `P s` eventually accepts,
it MUST reach `st1` with postcondition `Q s s'` and remaining fuel `fuel' ≤ fuel`. -/
def FsmLeads (table : Array PhaseEntry) (pubIo : PubIoMap) (memSize : Nat) (tape : FsmTape)
    (st0 st1 : Nat) (P : FsmState → Prop) (Q : FsmState → FsmState → Prop) : Prop :=
  ∀ (fuel : Nat) (s : FsmState),
    s.st = st0 → P s →
    runWhirVerFsmFuel table pubIo memSize tape fuel s = some true →
    ∃ (fuel' : Nat) (s' : FsmState),
      fuel' ≤ fuel ∧ s'.st = st1 ∧ Q s s' ∧
      runWhirVerFsmFuel table pubIo memSize tape fuel' s' = some true

/-- Strict-fuel variant (`fuel' < fuel`), useful for well-founded loop induction on `fuel`. -/
def FsmLeadsPos (table : Array PhaseEntry) (pubIo : PubIoMap) (memSize : Nat) (tape : FsmTape)
    (st0 st1 : Nat) (P : FsmState → Prop) (Q : FsmState → FsmState → Prop) : Prop :=
  ∀ (fuel : Nat) (s : FsmState),
    s.st = st0 → P s →
    runWhirVerFsmFuel table pubIo memSize tape fuel s = some true →
    ∃ (fuel' : Nat) (s' : FsmState),
      fuel' < fuel ∧ s'.st = st1 ∧ Q s s' ∧
      runWhirVerFsmFuel table pubIo memSize tape fuel' s' = some true

theorem fsmLeads_of_pos {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {st0 st1 : Nat} {P : FsmState → Prop} {Q : FsmState → FsmState → Prop}
    (h : FsmLeadsPos table pubIo memSize tape st0 st1 P Q) :
    FsmLeads table pubIo memSize tape st0 st1 P Q := by
  intro fuel s hst hP hrun
  obtain ⟨f', s', hlt, hst', hQ, hrun'⟩ := h fuel s hst hP hrun
  exact ⟨f', s', Nat.le_of_lt hlt, hst', hQ, hrun'⟩

theorem fsmLeads_refl {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} (st0 : Nat) (P : FsmState → Prop) :
    FsmLeads table pubIo memSize tape st0 st0 P (fun s0 s1 => s1 = s0) := by
  intro fuel s hst _ hrun
  exact ⟨fuel, s, Nat.le_refl _, hst, rfl, hrun⟩

theorem fsmLeads_trans {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {st0 st1 st2 : Nat} {P0 P1 : FsmState → Prop}
    {Q0 Q1 Q2 : FsmState → FsmState → Prop}
    (h1 : FsmLeads table pubIo memSize tape st0 st1 P0 Q0)
    (hP1 : ∀ s0 s1, P0 s0 → Q0 s0 s1 → P1 s1)
    (h2 : FsmLeads table pubIo memSize tape st1 st2 P1 Q1)
    (hQ2 : ∀ s0 s1 s2, P0 s0 → Q0 s0 s1 → Q1 s1 s2 → Q2 s0 s2) :
    FsmLeads table pubIo memSize tape st0 st2 P0 Q2 := by
  intro fuel s0 hst0 hP0 hrun0
  obtain ⟨f1, s1, hle1, hst1, hQ0, hrun1⟩ := h1 fuel s0 hst0 hP0 hrun0
  obtain ⟨f2, s2, hle2, hst2, hQ1, hrun2⟩ := h2 f1 s1 hst1 (hP1 s0 s1 hP0 hQ0) hrun1
  exact ⟨f2, s2, Nat.le_trans hle2 hle1, hst2, hQ2 s0 s1 s2 hP0 hQ0 hQ1, hrun2⟩

theorem fsmLeads_conseq {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {st0 st1 : Nat} {P P' : FsmState → Prop}
    {Q Q' : FsmState → FsmState → Prop}
    (hP : ∀ s, P' s → P s)
    (h : FsmLeads table pubIo memSize tape st0 st1 P Q)
    (hQ : ∀ s0 s1, P' s0 → Q s0 s1 → Q' s0 s1) :
    FsmLeads table pubIo memSize tape st0 st1 P' Q' := by
  intro fuel s hst hP' hrun
  obtain ⟨f', s', hle, hst', hq, hrun'⟩ := h fuel s hst (hP s hP') hrun
  exact ⟨f', s', hle, hst', hQ s s' hP' hq, hrun'⟩

/-- Fuel-decreasing loop induction: if every iteration from `stLoop` with invariant `I s` either
exits to `stExit` with postcondition `Post s s'` OR strictly consumes fuel and returns to
`stLoop` with `I s'` (transitively composing into `Post`), then `stLoop` leads to `stExit`. -/
theorem fsmLeads_while_fuel {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {stLoop stExit : Nat}
    (I : FsmState → Prop) (Post : FsmState → FsmState → Prop)
    (hstep : ∀ fuel s, s.st = stLoop → I s →
      runWhirVerFsmFuel table pubIo memSize tape fuel s = some true →
      (∃ f' s', f' ≤ fuel ∧ s'.st = stExit ∧ Post s s' ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true) ∨
      (∃ f' s', f' < fuel ∧ s'.st = stLoop ∧ I s' ∧
        (∀ sFin, Post s' sFin → Post s sFin) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true)) :
    FsmLeads table pubIo memSize tape stLoop stExit I Post := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro s hst hI hrun
    rcases hstep fuel s hst hI hrun with
      ⟨f', s', hle, hst', hP, hrun'⟩ | ⟨f', s', hlt, hst', hI', hcomp, hrun'⟩
    · exact ⟨f', s', hle, hst', hP, hrun'⟩
    · obtain ⟨f2, s2, hle2, hst2, hP2, hrun2⟩ := ih f' hlt s' hst' hI' hrun'
      exact ⟨f2, s2, Nat.le_trans hle2 (Nat.le_of_lt hlt), hst2, hcomp s2 hP2, hrun2⟩

/-- Single-step extraction from an accepting `runWhirVerFsmFuel` run. -/
theorem fsmStep_of_accept {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {fuel : Nat} {s : FsmState} {entry : PhaseEntry}
    (hget : table[s.st]? = some entry)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    s.step < 2 ^ 24 ∧
    (fsmStep pubIo memSize tape entry s = some (Sum.inl true) ∨
     ∃ (f' : Nat) (s' : FsmState),
       fuel = f' + 1 ∧
       fsmStep pubIo memSize tape entry s = some (Sum.inr s') ∧
       runWhirVerFsmFuel table pubIo memSize tape f' s' = some true) := by
  cases fuel with
  | zero => simp [runWhirVerFsmFuel] at hrun
  | succ f' =>
    simp only [runWhirVerFsmFuel, hget] at hrun
    by_cases hst : s.step ≥ 2 ^ 24
    · simp only [fsmStep, hst, ↓reduceIte] at hrun; cases hrun
    · refine ⟨Nat.lt_of_not_ge hst, ?_⟩
      cases hstep : fsmStep pubIo memSize tape entry s with
      | none => simp [hstep] at hrun
      | some res =>
        cases res with
        | inl ok =>
          simp only [hstep, Option.some.injEq] at hrun
          subst hrun; exact Or.inl rfl
        | inr s' =>
          simp only [hstep] at hrun
          exact Or.inr ⟨f', s', rfl, rfl, hrun⟩

/-! ## 5. One-Shot `fsmStep` Reductions for All 39 Opcodes (`op = 0..38`) -/

section OpSteps

variable {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape} {s : FsmState}

/-- O(1) top-down `↓reduceIte` dispatcher: peels `s.step ≥ 2 ^ 24`, substitutes `entry.op = opK`,
and collapses the 39-branch `if` ladder without ever visiting untaken branches or unfolding
`Blake2b.compress` / `GoldilocksExt5.mul`. -/
syntax "fsm_dispatch " ident ident : tactic
macro_rules
  | `(tactic| fsm_dispatch $hop $hst) =>
    `(tactic| (
      unfold fsmStep
      rw [ite_eq_right (Nat.not_le.mpr $hst), ($hop)]
      simp only [opMLoadE, opMLoadY, opMStoreE, opMLoadA0, opMLinMem, opMStoreImm, opMRegLin,
        opMHorner, opMFoldPair, opMPwTerm, opMYSq, opMBrEq, opMrkLeafR0Even, opMrkLeafR0Odd,
        opMrkAssertE0, opMMulMem, opMrkInv, opFsmHaltAccept, opFsmRetA0, opChPubIo, opChB2Call,
        opChStoreA0, opChB2ReadOut, opChPackValPair, opChPackU32Pair, opChSplitU64,
        opChMrkMergeInt, opChMrkMergeSib0, opChMrkMergeSib1, opChMrkMarkNode, opChDagPush,
        opChDagPop, opChERotate, opChMovIdx, opChMovJ, opChMovA1, opChWitA0, opChSetE0, opChGetE0,
        Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      first | done | rfl))

/-- `op = 0` (`OP_M_LOAD_E`). -/
theorem fsmStep_op0 (entry : PhaseEntry) (hop : entry.op = opMLoadE) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr { s with step := s.step + 1, st := entry.nxt, e := s.mem addr }) := by
  fsm_dispatch hop hst

/-- `op = 1` (`OP_M_LOAD_Y`). -/
theorem fsmStep_op1 (entry : PhaseEntry) (hop : entry.op = opMLoadY) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr { s with step := s.step + 1, st := entry.nxt, y := s.mem addr }) := by
  fsm_dispatch hop hst

/-- `op = 2` (`OP_M_STORE_E`). -/
theorem fsmStep_op2 (entry : PhaseEntry) (hop : entry.op = opMStoreE) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr { s with step := s.step + 1, st := entry.nxt, mem := memWrite s.mem addr s.e }) := by
  fsm_dispatch hop hst

/-- `op = 3` (`OP_M_LOAD_A0`). -/
theorem fsmStep_op3 (entry : PhaseEntry) (hop : entry.op = opMLoadA0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr { s with step := s.step + 1, st := entry.nxt, a0 := (s.mem addr).c0 }) := by
  fsm_dispatch hop hst

/-- `op = 4` (`OP_M_LIN_MEM`). -/
theorem fsmStep_op4 (entry : PhaseEntry) (hop : entry.op = opMLinMem) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr
        { s with
          step := s.step + 1, st := entry.nxt,
          e := s.e.add ((GoldilocksExt5.embed entry.p2).mul (s.mem addr)) }) := by
  fsm_dispatch hop hst

/-- `op = 5` (`OP_M_STORE_IMM`). -/
theorem fsmStep_op5 (entry : PhaseEntry) (hop : entry.op = opMStoreImm) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr
        { s with
          step := s.step + 1, st := entry.nxt,
          mem := memWrite s.mem addr (GoldilocksExt5.embed entry.p2) }) := by
  fsm_dispatch hop hst

/-- `op = 6` (`OP_M_REG_LIN`). -/
theorem fsmStep_op6 (entry : PhaseEntry) (hop : entry.op = opMRegLin) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let rSel := entry.p0.toNat
      if rSel ≥ 4 then none
      else
        let vSel := match rSel with | 0 => s.idx | 1 => s.j | 2 => s.a0 | _ => s.a1
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            a0 := (s.a0.add entry.p2).add (entry.p1.mul vSel) }) := by
  fsm_dispatch hop hst

/-- `op = 7` (`OP_M_HORNER`). -/
theorem fsmStep_op7 (entry : PhaseEntry) (hop : entry.op = opMHorner) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add s.j).toNat
      if addr ≥ memSize then none
      else
        let e' := (s.e.mul s.y).add (s.mem addr)
        if s.j == Goldilocks.zero then
          some (Sum.inr { s with step := s.step + 1, st := entry.nxt, j := Goldilocks.zero, e := e' })
        else
          some (Sum.inr { s with step := s.step + 1, st := s.st, j := s.j.sub Goldilocks.one, e := e' }) := by
  fsm_dispatch hop hst

/-- `op = 8` (`OP_M_FOLD_PAIR`). -/
theorem fsmStep_op8 (entry : PhaseEntry) (hop : entry.op = opMFoldPair) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add s.a0).toNat
      if addr ≥ memSize then none
      else some (Sum.inr
        { s with
          step := s.step + 1, st := entry.nxt,
          e := (((s.mem addr).sub s.e).mul s.y).add s.e }) := by
  fsm_dispatch hop hst

/-- `op = 9` (`OP_M_PW_TERM`). -/
theorem fsmStep_op9 (entry : PhaseEntry) (hop : entry.op = opMPwTerm) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add s.j).toNat
      if addr ≥ memSize then none
      else some (Sum.inr
        { s with
          step := s.step + 1, st := entry.nxt,
          j := s.j.add Goldilocks.one, a0 := Goldilocks.zero,
          e := ((s.mem addr).mul (s.y.sub GoldilocksExt5.one)).add GoldilocksExt5.one }) := by
  fsm_dispatch hop hst

/-- `op = 10` (`OP_M_Y_SQ`). -/
theorem fsmStep_op10 (entry : PhaseEntry) (hop : entry.op = opMYSq) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, y := s.y.mul s.y }) := by
  fsm_dispatch hop hst

/-- `op = 11` (`OP_M_BR_EQ`). -/
theorem fsmStep_op11 (entry : PhaseEntry) (hop : entry.op = opMBrEq) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      if s.a0 == entry.p1 then some (Sum.inr { s with step := s.step + 1, st := entry.p2.toNat })
      else some (Sum.inr { s with step := s.step + 1, st := entry.nxt }) := by
  fsm_dispatch hop hst

/-- `op = 12` (`OP_MRK_LEAF_R0_EVEN`). -/
theorem fsmStep_op12 (entry : PhaseEntry) (hop : entry.op = opMrkLeafR0Even) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let v := tape.witScalar s.step
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else
        let mv := (s.y.mul (GoldilocksExt5.embed v)).add (s.mem addr)
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            j := s.j.add Goldilocks.one, a0 := s.a0.add Goldilocks.one, a1 := v,
            mem := memWrite s.mem addr mv }) := by
  fsm_dispatch hop hst

/-- `op = 13` (`OP_MRK_LEAF_R0_ODD`). -/
theorem fsmStep_op13 (entry : PhaseEntry) (hop : entry.op = opMrkLeafR0Odd) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let v := tape.witScalar s.step
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else if tape.packTable s.e.c0.toNat != (s.a1.toNat.toUInt64, v.toNat.toUInt64) then none
      else
        let mv := (s.y.mul (GoldilocksExt5.embed v)).add (s.mem addr)
        let e' : GoldilocksExt5 := ⟨s.e.c0.add Goldilocks.one, s.e.c1, s.e.c2, s.e.c3, s.e.c4⟩
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            j := s.j.add Goldilocks.one, a0 := s.a0.add Goldilocks.one, e := e',
            mem := memWrite s.mem addr mv }) := by
  fsm_dispatch hop hst

/-- `op = 14` (`OP_MRK_ASSERT_E0`). -/
theorem fsmStep_op14 (entry : PhaseEntry) (hop : entry.op = opMrkAssertE0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      if s.e == GoldilocksExt5.zero then
        some (Sum.inr { s with step := s.step + 1, st := entry.nxt })
      else none := by
  fsm_dispatch hop hst

/-- `op = 15` (`OP_M_MUL_MEM`). -/
theorem fsmStep_op15 (entry : PhaseEntry) (hop : entry.op = opMMulMem) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else some (Sum.inr { s with step := s.step + 1, st := entry.nxt, e := s.e.mul (s.mem addr) }) := by
  fsm_dispatch hop hst

/-- `op = 16` (`OP_MRK_INV`). -/
theorem fsmStep_op16 (entry : PhaseEntry) (hop : entry.op = opMrkInv) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := (entry.p0.add (entry.p1.mul s.a0)).toNat
      if addr ≥ memSize then none
      else
        let invV := tape.invWit s.step
        if invV.mul (s.mem addr) == GoldilocksExt5.one then
          some (Sum.inr { s with step := s.step + 1, st := entry.nxt, e := invV })
        else none := by
  fsm_dispatch hop hst

/-- `op = 17` (`OP_FSM_HALT_ACCEPT`). -/
theorem fsmStep_op17 (entry : PhaseEntry) (hop : entry.op = opFsmHaltAccept) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      if s.a0 == Goldilocks.one then some (Sum.inl true) else none := by
  fsm_dispatch hop hst

/-- `op = 18` (`OP_FSM_RET_A0`). -/
theorem fsmStep_op18 (entry : PhaseEntry) (hop : entry.op = opFsmRetA0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := s.a0.toNat }) := by
  fsm_dispatch hop hst

/-- `op = 19` (`OP_CH_PUB_IO`). -/
theorem fsmStep_op19 (entry : PhaseEntry) (hop : entry.op = opChPubIo) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      match pubIo (entry.p0.add s.j).toNat with
      | none => none
      | some (b0, b1, b2, b3) =>
        some (Sum.inr { s with step := s.step + 1, st := entry.nxt, e := ⟨b0, b1, b2, b3, Goldilocks.zero⟩ }) := by
  fsm_dispatch hop hst

/-- `op = 20` (`OP_CH_B2_CALL`). -/
theorem fsmStep_op20 (entry : PhaseEntry) (hop : entry.op = opChB2Call) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let tLo := (entry.p0.add s.a1).toNat
      let f0 := entry.p1.toNat
      let isFirst := entry.p2.toNat
      if f0 ≥ 2 || isFirst ≥ 2 || tLo ≥ 2 ^ 32 then none
      else if isFirst == 1 && s.e.c0.toNat ≥ numBlake2bDomains then none
      else
        let hIn := if isFirst == 1 then blake2bDomainH0 s.e.c0.toNat else tape.b2Table s.e.c0.toNat
        let blk := packTableBlock tape.packTable s.a0.toNat
        if tape.b2Table s.a0.toNat == Blake2b.compress hIn blk tLo.toUInt64 0 (f0 == 1) then
          some (Sum.inr { s with step := s.step + 1, st := entry.nxt })
        else none := by
  fsm_dispatch hop hst

/-- `op = 21` (`OP_CH_STORE_A0`). -/
theorem fsmStep_op21 (entry : PhaseEntry) (hop : entry.op = opChStoreA0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let addr := entry.p0.toNat
      if addr ≥ memSize then none
      else
        let vNew := s.a0.add entry.p2
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt, a0 := vNew,
            mem := memWrite s.mem addr (GoldilocksExt5.embed vNew) }) := by
  fsm_dispatch hop hst

/-- `op = 22` (`OP_CH_B2_READ_OUT`). -/
theorem fsmStep_op22 (entry : PhaseEntry) (hop : entry.op = opChB2ReadOut) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let lane := s.j.toNat
      if lane ≥ 4 then none
      else
        let (b0, b1, b2, b3) := digest64LaneLimbs (tape.b2Table s.a0.toNat) lane
        some (Sum.inr { s with step := s.step + 1, st := entry.nxt, e := ⟨b0, b1, b2, b3, Goldilocks.zero⟩ }) := by
  fsm_dispatch hop hst

/-- `op = 23` (`OP_CH_PACK_VAL_PAIR`). -/
theorem fsmStep_op23 (entry : PhaseEntry) (hop : entry.op = opChPackValPair) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      if tape.packTable s.a0.toNat == (s.a1.toNat.toUInt64, s.e.c0.toNat.toUInt64) then
        some (Sum.inr { s with step := s.step + 1, st := entry.nxt, a0 := s.a0.add Goldilocks.one })
      else none := by
  fsm_dispatch hop hst

/-- `op = 24` (`OP_CH_PACK_U32_PAIR`). -/
theorem fsmStep_op24 (entry : PhaseEntry) (hop : entry.op = opChPackU32Pair) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let lo0 := s.e.c0.toNat; let hi0 := s.e.c1.toNat
      let lo1 := s.e.c2.toNat; let hi1 := s.e.c3.toNat
      if lo0 ≥ 2 ^ 32 || hi0 ≥ 2 ^ 32 || lo1 ≥ 2 ^ 32 || hi1 ≥ 2 ^ 32 then none
      else
        let w0 := lo0.toUInt64 ||| (hi0.toUInt64 <<< 32)
        let w1 := lo1.toUInt64 ||| (hi1.toUInt64 <<< 32)
        if tape.packTable s.a0.toNat == (w0, w1) then
          some (Sum.inr { s with step := s.step + 1, st := entry.nxt, a0 := s.a0.add Goldilocks.one })
        else none := by
  fsm_dispatch hop hst

/-- `op = 25` (`OP_CH_SPLIT_U64`). -/
theorem fsmStep_op25 (entry : PhaseEntry) (hop : entry.op = opChSplitU64) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let mode := entry.p0.toNat
      let x := s.a0.toNat
      if mode == splitModeU32 then
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            a0 := Goldilocks.ofNat (x % 2 ^ 32), a1 := Goldilocks.ofNat (x / 2 ^ 32) })
      else if mode == splitModeByte then
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            a0 := Goldilocks.ofNat (x % 256), a1 := Goldilocks.ofNat (x / 256) })
      else if mode == splitModeBit then
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            a0 := Goldilocks.ofNat (x % 2), a1 := Goldilocks.ofNat (x / 2) })
      else none := by
  fsm_dispatch hop hst

/-- `op = 26` (`OP_CH_MRK_MERGE_INT`). -/
theorem fsmStep_op26 (entry : PhaseEntry) (hop : entry.op = opChMrkMergeInt) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let hNode := s.y.c0.toNat
      let exp := Blake2bDomain.whirNode.compressPair
        (tape.b2Table s.e.c0.toNat) (tape.b2Table s.e.c1.toNat)
      if tape.b2Table hNode == exp then
        let y' : GoldilocksExt5 := ⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩
        some (Sum.inr
          { s with
            step := s.step + 1, st := entry.nxt,
            idx := s.idx.add Goldilocks.one, j := s.j.sub Goldilocks.one, a0 := s.idx,
            e := ⟨Goldilocks.one, s.y.c0, s.e.c2, s.e.c3, Goldilocks.zero⟩, y := y' })
      else none := by
  fsm_dispatch hop hst

/-- `op = 27` (`OP_CH_MRK_MERGE_SIB0`). -/
theorem fsmStep_op27 (entry : PhaseEntry) (hop : entry.op = opChMrkMergeSib0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let b := tape.witSib s.step
      if (b 0).toNat ≥ 2 ^ 32 || (b 1).toNat ≥ 2 ^ 32 || (b 2).toNat ≥ 2 ^ 32 || (b 3).toNat ≥ 2 ^ 32 ||
         (b 4).toNat ≥ 2 ^ 32 || (b 5).toNat ≥ 2 ^ 32 || (b 6).toNat ≥ 2 ^ 32 || (b 7).toNat ≥ 2 ^ 32 then none
      else
        let pb := ((Goldilocks.ofNat 8).mul s.y.c0 |>.add entry.p0).toNat
        let w0 := (b 0).toNat.toUInt64 ||| ((b 1).toNat.toUInt64 <<< 32)
        let w1 := (b 2).toNat.toUInt64 ||| ((b 3).toNat.toUInt64 <<< 32)
        let w2 := (b 4).toNat.toUInt64 ||| ((b 5).toNat.toUInt64 <<< 32)
        let w3 := (b 6).toNat.toUInt64 ||| ((b 7).toNat.toUInt64 <<< 32)
        if tape.packTable pb == (w0, w1) && tape.packTable (pb + 1) == (w2, w3) then
          some (Sum.inr { s with step := s.step + 1, st := entry.nxt })
        else none := by
  fsm_dispatch hop hst

/-- `op = 28` (`OP_CH_MRK_MERGE_SIB1`). -/
theorem fsmStep_op28 (entry : PhaseEntry) (hop : entry.op = opChMrkMergeSib1) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let b := tape.witSib s.step
      let bitU := entry.p1.toNat
      if bitU ≥ 2 ||
         (b 0).toNat ≥ 2 ^ 32 || (b 1).toNat ≥ 2 ^ 32 || (b 2).toNat ≥ 2 ^ 32 || (b 3).toNat ≥ 2 ^ 32 ||
         (b 4).toNat ≥ 2 ^ 32 || (b 5).toNat ≥ 2 ^ 32 || (b 6).toNat ≥ 2 ^ 32 || (b 7).toNat ≥ 2 ^ 32 then none
      else
        let hNode := s.y.c0.toNat
        let pb := (((Goldilocks.ofNat 8).mul s.y.c0).add entry.p0 |>.add (Goldilocks.ofNat 2)).toNat
        let w0 := (b 0).toNat.toUInt64 ||| ((b 1).toNat.toUInt64 <<< 32)
        let w1 := (b 2).toNat.toUInt64 ||| ((b 3).toNat.toUInt64 <<< 32)
        let w2 := (b 4).toNat.toUInt64 ||| ((b 5).toNat.toUInt64 <<< 32)
        let w3 := (b 6).toNat.toUInt64 ||| ((b 7).toNat.toUInt64 <<< 32)
        let child := tape.b2Table s.e.c0.toNat
        let sibOff := if bitU == 0 then 4 else 0
        let sib := packTableDigest tape.packTable (8 * hNode + sibOff)
        let (leftD, rightD) := if bitU == 0 then (child, sib) else (sib, child)
        let exp := Blake2bDomain.whirNode.compressPair leftD rightD
        if tape.packTable pb == (w0, w1) && tape.packTable (pb + 1) == (w2, w3) &&
           tape.b2Table hNode == exp then
          let parIdx := (s.e.c2.sub entry.p1).mul inv2Base
          let y' : GoldilocksExt5 := ⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩
          some (Sum.inr
            { s with
              step := s.step + 1, st := entry.nxt,
              idx := s.idx.add Goldilocks.one, a0 := s.idx,
              e := ⟨Goldilocks.one, s.y.c0, s.e.c1, parIdx, Goldilocks.zero⟩, y := y' })
        else none := by
  fsm_dispatch hop hst

/-- `op = 29` (`OP_CH_MRK_MARK_NODE`). -/
theorem fsmStep_op29 (entry : PhaseEntry) (hop : entry.op = opChMrkMarkNode) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let sV := tape.witScalar s.step
      let addr := (entry.p0.add sV).toNat
      if sV.toNat ≥ 4096 || addr ≥ memSize then none
      else
        let mv := s.mem addr
        if mv.c0 != Goldilocks.one then none
        else
          let mv' : GoldilocksExt5 := ⟨Goldilocks.zero, mv.c1, mv.c2, mv.c3, mv.c4⟩
          some (Sum.inr
            { s with
              step := s.step + 1, st := entry.nxt,
              a0 := mv.c3, a1 := mv.c2.add Goldilocks.one,
              e := ⟨mv.c1, mv.c2.add Goldilocks.one, mv.c3, mv.c4, Goldilocks.zero⟩,
              mem := memWrite s.mem addr mv' }) := by
  fsm_dispatch hop hst

/-- `op = 30` (`OP_CH_DAG_PUSH`). -/
theorem fsmStep_op30 (entry : PhaseEntry) (hop : entry.op = opChDagPush) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let regId := (entry.p0.add s.j).toNat
      if tape.dagRegs regId == s.e then
        some (Sum.inr { s with step := s.step + 1, st := entry.nxt })
      else none := by
  fsm_dispatch hop hst

/-- `op = 31` (`OP_CH_DAG_POP`). -/
theorem fsmStep_op31 (entry : PhaseEntry) (hop : entry.op = opChDagPop) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      let regId := (entry.p0.add s.j).toNat
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, e := tape.dagRegs regId }) := by
  fsm_dispatch hop hst

/-- `op = 32` (`OP_CH_E_ROTATE`). -/
theorem fsmStep_op32 (entry : PhaseEntry) (hop : entry.op = opChERotate) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr
        { s with
          step := s.step + 1, st := entry.nxt, a0 := s.e.c0,
          e := ⟨s.e.c1, s.e.c2, s.e.c3, s.e.c4, s.a0⟩ }) := by
  fsm_dispatch hop hst

/-- `op = 33` (`OP_CH_MOV_IDX`). -/
theorem fsmStep_op33 (entry : PhaseEntry) (hop : entry.op = opChMovIdx) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, idx := s.a0 }) := by
  fsm_dispatch hop hst

/-- `op = 34` (`OP_CH_MOV_J`). -/
theorem fsmStep_op34 (entry : PhaseEntry) (hop : entry.op = opChMovJ) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, j := s.a0 }) := by
  fsm_dispatch hop hst

/-- `op = 35` (`OP_CH_MOV_A1`). -/
theorem fsmStep_op35 (entry : PhaseEntry) (hop : entry.op = opChMovA1) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, a1 := s.a0 }) := by
  fsm_dispatch hop hst

/-- `op = 36` (`OP_CH_WIT_A0`). -/
theorem fsmStep_op36 (entry : PhaseEntry) (hop : entry.op = opChWitA0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, a0 := tape.witScalar s.step }) := by
  fsm_dispatch hop hst

/-- `op = 37` (`OP_CH_SET_E0`). -/
theorem fsmStep_op37 (entry : PhaseEntry) (hop : entry.op = opChSetE0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr
        { s with
          step := s.step + 1, st := entry.nxt,
          e := ⟨s.a0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ }) := by
  fsm_dispatch hop hst

/-- `op = 38` (`OP_CH_GET_E0`). -/
theorem fsmStep_op38 (entry : PhaseEntry) (hop : entry.op = opChGetE0) (hst : s.step < 2 ^ 24) :
    fsmStep pubIo memSize tape entry s =
      some (Sum.inr { s with step := s.step + 1, st := entry.nxt, a0 := s.e.c0 }) := by
  fsm_dispatch hop hst

end OpSteps

/-! ## 6. Fail Trap & Subroutine Call/Return Framing -/

/-- Canonical 2-instruction `WhirVerFsm` fail trap:
`failSt: OP_M_REG_LIN 2 (-1) 0 (failSt + 1)` (`a0 := 0`),
`failSt + 1: OP_FSM_HALT_ACCEPT 0 0 0` (rejects because `a0 = 0 ≠ 1`). -/
def IsFailTrap (table : Array PhaseEntry) (failSt : Nat) : Prop :=
  table[failSt]? = some (PhaseEntry.ofNat opMRegLin 2 18446744069414584320 0 (failSt + 1)) ∧
  table[failSt + 1]? = some (PhaseEntry.ofNat opFsmHaltAccept 0 0 0 (failSt + 2))

/-- No accepting `runWhirVerFsmFuel` run can ever reach a `failSt` satisfying `IsFailTrap`. -/
theorem fsmFailTrap_never_accepts {table : Array PhaseEntry} {pubIo : PubIoMap}
    {memSize : Nat} {tape : FsmTape} {failSt : Nat} (hf : IsFailTrap table failSt)
    {fuel : Nat} {s : FsmState} (hst : s.st = failSt)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) : False := by
  obtain ⟨hst_lt, hcase⟩ := fsmStep_of_accept (hst ▸ hf.1) hrun
  rw [fsmStep_op6 _ rfl hst_lt] at hcase
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt] at hcase
  have h2lt : (Goldilocks.ofNat 2).toNat = 2 :=
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
  simp only [h2lt, show ¬(2 ≥ 4) by omega, ↓reduceIte] at hcase
  rcases hcase with hhalt | ⟨f', s', _, hstep, hrun'⟩
  · cases hhalt
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep
    have ha0 : (s.a0.add (Goldilocks.ofNat 0)).add
        ((Goldilocks.ofNat 18446744069414584320).mul s.a0) = Goldilocks.zero :=
      gl_add_negOne_mul_self s.a0 Goldilocks.zero
    rw [ha0] at hstep
    subst hstep
    obtain ⟨hst2_lt, hcase2⟩ := fsmStep_of_accept (by simpa [hst] using hf.2) hrun'
    rw [fsmStep_op17 _ rfl hst2_lt] at hcase2
    have h0ne1 : (Goldilocks.zero == Goldilocks.one) = false :=
      beq_false_of_ne (Ne.symm gl_ne_zero_of_one)
    simp [h0ne1] at hcase2

/-- 1-cycle call (`OP_M_STORE_IMM raAddr 0 retSt subSt`) + 2-cycle return
(`OP_M_LOAD_A0 raAddr 0 0; OP_FSM_RET_A0 0 0 0`) framing combinator. -/
theorem fsm_call_ret {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat}
    {tape : FsmTape} {callSt subSt retEntry retSt raAddr : Nat}
    {P : FsmState → Prop} {Q : FsmState → FsmState → Prop}
    (hra_lt : raAddr < memSize)
    (hmem_ord : memSize ≤ Goldilocks.order)
    (hret_lt : retSt < Goldilocks.order)
    (hcall : table[callSt]? = some (PhaseEntry.ofNat opMStoreImm raAddr 0 retSt subSt))
    (hret0 : table[retEntry]? = some (PhaseEntry.ofNat opMLoadA0 raAddr 0 0 (retEntry + 1)))
    (hret1 : table[retEntry + 1]? = some (PhaseEntry.ofNat opFsmRetA0 0 0 0 (retEntry + 2)))
    (hsub : FsmLeads table pubIo memSize tape subSt retEntry
      (fun s => ∃ s0, P s0 ∧ s.idx = s0.idx ∧ s.j = s0.j ∧ s.a0 = s0.a0 ∧ s.a1 = s0.a1 ∧
        s.e = s0.e ∧ s.y = s0.y ∧ s.mem = memWrite s0.mem raAddr (GoldilocksExt5.embed (Goldilocks.ofNat retSt)))
      (fun s1 s2 => s2.mem raAddr = GoldilocksExt5.embed (Goldilocks.ofNat retSt) ∧ Q s1 s2)) :
    FsmLeads table pubIo memSize tape callSt retSt P
      (fun s0 s3 => ∃ s1 s2,
        s1 = { s0 with
          step := s0.step + 1, st := subSt,
          mem := memWrite s0.mem raAddr (GoldilocksExt5.embed (Goldilocks.ofNat retSt)) } ∧
        Q s1 s2 ∧
        s3 = { s2 with step := s2.step + 2, st := retSt, a0 := Goldilocks.ofNat retSt }) := by
  intro fuel s0 hst0 hP0 hrun0
  obtain ⟨hst_lt, hcase⟩ := fsmStep_of_accept (hst0 ▸ hcall) hrun0
  rw [fsmStep_op5 _ rfl hst_lt] at hcase
  simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_p2, phaseEntry_ofNat_nxt] at hcase
  have haddr : ((Goldilocks.ofNat raAddr).add ((Goldilocks.ofNat 0).mul s0.a0)).toNat = raAddr := by
    rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_zero_mul, gl_add_zero]
    exact gl_toNat_ofNat_lt (by omega)
  simp only [haddr, not_le.mpr hra_lt, ↓reduceIte] at hcase
  rcases hcase with hhalt | ⟨f1, s1, hf1, hstep1, hrun1⟩
  · cases hhalt
  · simp only [Option.some.injEq, Sum.inr.injEq] at hstep1
    have hs1 : s1 = { s0 with
        step := s0.step + 1, st := subSt,
        mem := memWrite s0.mem raAddr (GoldilocksExt5.embed (Goldilocks.ofNat retSt)) } := hstep1.symm
    have hPsub : ∃ s0', P s0' ∧ s1.idx = s0'.idx ∧ s1.j = s0'.j ∧ s1.a0 = s0'.a0 ∧
        s1.a1 = s0'.a1 ∧ s1.e = s0'.e ∧ s1.y = s0'.y ∧
        s1.mem = memWrite s0'.mem raAddr (GoldilocksExt5.embed (Goldilocks.ofNat retSt)) :=
      ⟨s0, hP0, by simp [hs1], by simp [hs1], by simp [hs1], by simp [hs1],
        by simp [hs1], by simp [hs1], by simp [hs1]⟩
    obtain ⟨f2, s2, hle2, hst2, ⟨hmra, hQ12⟩, hrun2⟩ := hsub f1 s1 (by simp [hs1]) hPsub hrun1
    obtain ⟨hst2_lt, hcase2⟩ := fsmStep_of_accept (hst2 ▸ hret0) hrun2
    rw [fsmStep_op3 _ rfl hst2_lt] at hcase2
    simp only [phaseEntry_ofNat_p0, phaseEntry_ofNat_p1, phaseEntry_ofNat_nxt] at hcase2
    have haddr2 : ((Goldilocks.ofNat raAddr).add ((Goldilocks.ofNat 0).mul s2.a0)).toNat = raAddr := by
      rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_zero_mul, gl_add_zero]
      exact gl_toNat_ofNat_lt (by omega)
    simp only [haddr2, not_le.mpr hra_lt, ↓reduceIte] at hcase2
    rcases hcase2 with hhalt2 | ⟨f3, s2', hf3, hstep2', hrun2'⟩
    · cases hhalt2
    · simp only [Option.some.injEq, Sum.inr.injEq] at hstep2'
      have hs2' : s2' = { s2 with step := s2.step + 1, st := retEntry + 1, a0 := Goldilocks.ofNat retSt } := by
        rw [← hstep2', hmra, hst2]; rfl
      obtain ⟨hst3_lt, hcase3⟩ := fsmStep_of_accept (by rw [hs2']; exact hret1) hrun2'
      rw [fsmStep_op18 _ rfl hst3_lt] at hcase3
      rcases hcase3 with hhalt3 | ⟨f4, s3, hf4, hstep3, hrun3⟩
      · cases hhalt3
      · simp only [Option.some.injEq, Sum.inr.injEq] at hstep3
        have hs3 : s3 = { s2 with step := s2.step + 2, st := retSt, a0 := Goldilocks.ofNat retSt } := by
          rw [← hstep3, hs2']
          simp [gl_toNat_ofNat_lt hret_lt, Nat.add_assoc]
        exact ⟨f4, s3, by omega, by simp [hs3], ⟨s1, s2, hs1, hQ12, hs3⟩, hrun3⟩

/-! ## 7. Parameterized `WhirVerFsm` RAM Layout (`H4MemLayout`) & DAG Register Layout (`DagReg`) -/

-- Fixed `WhirVerDag` I/O register addresses (`hop4_whir_ver_air.rs::dag_reg`).
namespace DagReg
def pubInnerVk       : Nat := 16
def pubClaimDig      : Nat := 32
def pubHop3Vk        : Nat := 48
def alphaLu          : Nat := 64
def betaBus          : Nat := 65
def flat120          : Nat := 66
def zHi              : Nat := 186
def rSlot            : Nat := 218
def tauHi            : Nat := 222
def rHiLu            : Nat := 254
def zeta             : Nat := 286
def lamNum           : Nat := 287
def lamDen           : Nat := 288
def z0               : Nat := 289
def z1               : Nat := 290
def muA              : Nat := 291
def muB              : Nat := 292
def muC              : Nat := 293
def muD              : Nat := 294
def gammaSh          : Nat := 295
def zWhir            : Nat := 296
def targets          : Nat := 328
def batchGamma       : Nat := 348
def outPubRat        : Nat := 352
def outAirRhs        : Nat := 353
def outShiftClaim    : Nat := 354
def outShiftRhs      : Nat := 355
def outWhirInitClaim : Nat := 356
def constBase        : Nat := 360
end DagReg

/-- Parameterized `WhirVerFsm` RAM address layout (`hop4_whir_ver_air.rs::h4m`).
`maxQueries = 160` matches current `WhirVerTables.lean` (`LEAF_TAG=3948, NODES=4428`);
`maxQueries = 256` eliminates the `SPLIT_MODE_BYTE` (`< 256`) `LEAF_TAG`/`LEAF_FV`/`LEAF_Y`/`NODES`
aliasing bug (`LEAF_TAG=4236, LEAF_FV=4492, LEAF_Y=4748, NODES=5004`). -/
structure H4MemLayout where
  maxQueries : Nat
  deriving DecidableEq, Repr

namespace H4MemLayout

def prod160 : H4MemLayout := ⟨160⟩
def safe256 : H4MemLayout := ⟨256⟩

def constZero      : Nat := 0
def initConstBase  : Nat := 1
def constOne       : Nat := 1
def constInv2      : Nat := 2
def constGen7      : Nat := 3
def const2_32      : Nat := 4
def twid2x         : Nat := 5
def gkrLTbl        : Nat := 20
def gkrStepTbl     : Nat := 36
def rQ             : Nat := 52
def rLl            : Nat := 60
def rTwoLl         : Nat := 68
def rRemBits       : Nat := 76
def rFs            : Nat := 84
def omBits29       : Nat := 92
def vkPrefixBytes  : Nat := 121
def airSeedU32     : Nat := 281
def whirSeedU32    : Nat := 323
def initConstEnd   : Nat := 361
def nStartupConsts : Nat := 360

def constExtX      : Nat := 368
def constExtX2     : Nat := 369
def raL0           : Nat := 370
def raL1           : Nat := 371
def raL2           : Nat := 372
def arg0           : Nat := 373
def arg1           : Nat := 374
def arg2           : Nat := 375
def ret0           : Nat := 376
def tmpSt          : Nat := 377

def b2NextH        : Nat := 378
def b2Dom          : Nat := 379
def b2IsFirst      : Nat := 380
def b2HPrev        : Nat := 381
def b2TLo          : Nat := 382
def b2WCnt         : Nat := 383
def b2ByteAcc      : Nat := 384
def b2ByteShift    : Nat := 385
def b2PairId       : Nat := 386
def b2HCur         : Nat := 387

def chRoundId      : Nat := 388
def chSqzCtr       : Nat := 389
def chOutPos       : Nat := 390
def chPendCnt      : Nat := 391

def chStateW       : Nat := 392
def chPend0W       : Nat := 400
def chPend1W       : Nat := 408
def chOutW         : Nat := 416
def tmpDigW        : Nat := 424
def hopRoot0W      : Nat := 432
def curRootW       : Nat := 440
def nextRootW      : Nat := 448

def b2U32Buf       : Nat := 456
def pubInnerVk     : Nat := 488
def pubClaimDig    : Nat := 504
def pubHop3Vk      : Nat := 520
def pubHop4aVk     : Nat := 536

def vNum           : Nat := 552
def vDen           : Nat := 553
def claim          : Nat := 554
def lam            : Nat := 555
def pubRat         : Nat := 556
def batchGamma     : Nat := 557
def combRand       : Nat := 558
def crPow          : Nat := 559
def gluedCnt       : Nat := 560
def allAlphasLen   : Nat := 561

def t0             : Nat := 562
def t1             : Nat := 563
def t2             : Nat := 564
def t3             : Nat := 565
def t4             : Nat := 566
def t5             : Nat := 567
def t6             : Nat := 568
def t7             : Nat := 569
def i0             : Nat := 570
def i1             : Nat := 571
def i2             : Nat := 572
def chOutHalf      : Nat := 573
def subI0          : Nat := 574
def subI1          : Nat := 575
def subI2          : Nat := 576
def subT0          : Nat := 577
def subT1          : Nat := 578
def subT2          : Nat := 579
def scCoeffs       : Nat := 580
def gkrCur         : Nat := 586
def gkrCurL        : Nat := 587
def gkrCurStep     : Nat := 588
def rCur           : Nat := 589
def rCurQ          : Nat := 590
def rCurLl         : Nat := 591
def rCurTwoLl      : Nat := 592
def rCurRemBits    : Nat := 593
def rCurFs         : Nat := 594
def nUnique        : Nat := 595
def xCur           : Nat := 596
def twAcc          : Nat := 597
def pwAcc          : Nat := 598
def b2BlkW         : Nat := 600

def gkrRCur        : Nat := 616
def gkrUL          : Nat := 648
def gkrCh          : Nat := 680
def flat120        : Nat := 688
def zWhir          : Nat := 808
def targets        : Nat := 840
def allAlphas      : Nat := 860
def roundAlphas    : Nat := 892
def oodPts         : Nat := 900
def oodVals        : Nat := 904
def cosetBuf       : Nat := 908
def leafVals       : Nat := 924

def bitrevT0       : Nat := 1004
def bitrevT1       : Nat := 1260
def bitrevT2       : Nat := 1516
def bitrevT3       : Nat := 1772

def maxGlued       : Nat := 384
def gluedCoeff     : Nat := 1804
def gluedY         : Nat := gluedCoeff + maxGlued       -- 2188
def gluedStart     : Nat := gluedY + maxGlued           -- 2572
def maxResidual    : Nat := 512
def residual       : Nat := gluedStart + maxGlued       -- 2956
def queries        : Nat := residual + maxResidual      -- 3468

def roundYs  (L : H4MemLayout) : Nat := queries + L.maxQueries
def roundFvs (L : H4MemLayout) : Nat := L.roundYs + L.maxQueries
def leafTag  (L : H4MemLayout) : Nat := L.roundFvs + L.maxQueries
def leafFv   (L : H4MemLayout) : Nat := L.leafTag + L.maxQueries
def leafY    (L : H4MemLayout) : Nat := L.leafFv + L.maxQueries
def nodes    (L : H4MemLayout) : Nat := L.leafY + L.maxQueries

/-- Exact RAM-address witness for `prod160` matching `WhirVerTables.lean`. -/
theorem prod160_addrs :
    prod160.roundYs = 3628 ∧ prod160.roundFvs = 3788 ∧
    prod160.leafTag = 3948 ∧ prod160.leafFv = 4108 ∧
    prod160.leafY = 4268 ∧ prod160.nodes = 4428 := by
  decide

/-- When `L.maxQueries ≥ 256`, every byte-indexed (`< 256`) access to `leafTag`, `leafFv`,
and `leafY` stays strictly disjoint from all neighboring buffers and from `nodes`. -/
theorem safe_leaf_disjoint {L : H4MemLayout} (h256 : 256 ≤ L.maxQueries)
    {u v : Nat} (hu : u < 256) (hv : v < 256) :
    L.leafTag + u < L.leafFv ∧
    L.leafFv + u < L.leafY ∧
    L.leafY + u < L.nodes ∧
    L.leafTag + u ≠ L.leafFv + v ∧
    L.leafFv + u ≠ L.leafY + v ∧
    L.leafTag + u ≠ L.leafY + v := by
  simp only [leafTag, leafFv, leafY, nodes, roundFvs, roundYs]
  omega

end H4MemLayout

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
