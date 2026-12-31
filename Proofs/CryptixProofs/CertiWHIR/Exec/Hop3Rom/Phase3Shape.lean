import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
import CryptixProofs.CertiFRI.Exec.Stark.Arith

/-! # Hop 3 Phase 3 circuit shape loop

The checked caller uses the same width and constraint-count subroutine
as key hashing. Each iteration observes two computed cells and five
metadata fields, in the order of the verifier's shape message.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open Observe (observePc observeVal)
open private Initialize.exec_set Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private kept dirty_test prefix_length unchanged apply_value change_stream
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private ObserveVk.count_pending ObserveVk.pending_length ObserveVk.digest_preserved
  room_left room_right total_bound from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private exec_vh_loadCmTo from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1VkHash

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ci : Nat} {fri : FriParams} {d : Digest64} {sys : System Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {claimDig : Digest64}

namespace Shape

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private inductive Source where
  | absolute (a : Nat)
  | metadata (offset : Nat)

private def Source.addr (i : Nat) : Source → Nat
  | .absolute a => a
  | .metadata j => Hop3ProdRam.circMeta + 16*i + j

private def Source.code : Source → List VmInstr
  | .absolute a => emitB2PushValAddr a observePc
  | .metadata j => (emitLoadCm Hop3ProdRam.circMeta (Hop3ProdRam.t 0) j ++
      emitStoreR0Abs Ram.ARG0) ++ [insJal observePc]

private def fields : List Source := [
  .absolute (Hop3ProdRam.t 2), .metadata CmOff.MAX_DEG,
  .metadata CmOff.PREP_H, .metadata CmOff.PREP_W, .metadata CmOff.MAIN_W,
  .absolute (Hop3ProdRam.t 1), .metadata CmOff.LKP_GSIZE]

private def test := emitLoadAbs Hop3ProdRam.nCirc ++ ([insMovFromR0 2] ++
  (emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 6806]))

private def advance := (emitLoadAbs (Hop3ProdRam.t 0) ++ ([insAddi 1] ++
  emitStoreR0Abs (Hop3ProdRam.t 0))) ++ [insJmp 6604]

private def loop := test ++ (emitP1VhS2wCc 6612 b2 ++ (fields.flatMap Source.code ++ advance))

def main : List VmInstr :=
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0)) ++ loop

/-- The application frame excludes exactly the five loop temporaries. -/
def frame (a : Nat) : Prop :=
  StdRam.APP_BASE ≤ a ∧ ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 5)

end Shape

/-- Authenticate the existing prefix and check every phase-loop instruction. -/
def ProductionRom.checkShape (prog : Array VmInstr) : Bool :=
  ProductionRom.checkVkAuth prog && checkAt prog 6598 Shape.main

theorem Shape.main_length : Shape.main.length = 208 := by rfl

namespace Shape

private theorem cast_nat (n : Nat) : (fieldOfNat n : Goldilocks) = Goldilocks.ofNat n := by
  apply toZMod_injective
  rw [toZMod_ofNat]
  exact Cryptix.CertiFRI.Exec.Stark.toModel_fieldOfNat goldilocks_refines n

private def values (c : Circuit Goldilocks) : List Nat :=
  [c.constraintCount, c.maxConstraintDegree, c.preprocessedHeight, c.preprocessedWidth,
   c.mainWidth, c.stage2Width, c.lookupGroupSize]

private def encode (n : Nat) := Wire.encFelt (Goldilocks.ofNat n)

private def payload (c : Circuit Goldilocks) := (values c).flatMap encode

private theorem encode_len (n : Nat) : (encode n).length = 8 := rfl

private theorem encoded_length (ns : List Nat) : (ns.flatMap encode).length = 8 * ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.flatMap_cons, List.length_append, encode_len, ih, List.length_cons]; omega

private theorem one_value (c : V7BatchChState) (ok : c.ok = true) (n : Nat) :
    let next := v7BatchChallenger.observe c (observeNat n)
    next.ok = true ∧ next.inner.pending.data.toList = c.inner.pending.data.toList ++ encode n := by
  simp only [v7BatchChallenger, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    observeNat, cast_nat, V7Challenger.observeBase, V7Challenger.observeBytes,
    ByteArray.data_append, Array.toList_append, true_and]
  have enc := pushWord64_eq_append_encU64 ByteArray.empty (Goldilocks.ofNat n).val
  exact congrArg (c.inner.pending.data.toList ++ ·) enc

private theorem observe_nats (c : V7BatchChState) (ok : c.ok = true) (ns : List Nat) :
    (v7BatchChallenger.observeAll c (ns.map observeNat)).inner.pending.data.toList =
      c.inner.pending.data.toList ++ ns.flatMap encode := by
  induction ns generalizing c with
  | nil => simp [Challenger.observeAll]
  | cons n ns ih =>
    obtain ⟨valid,pushed⟩ := one_value c ok n
    rw [List.map_cons, List.flatMap_cons]
    change (v7BatchChallenger.observeAll (v7BatchChallenger.observe c (observeNat n))
      (ns.map observeNat)).inner.pending.data.toList = _
    rw [ih _ valid, pushed, List.append_assoc]

/-- The installed transparent batch challenger after the complete shape message. -/
def afterShape (sys : System Goldilocks Digest64) (d : Digest64) : V7BatchChState :=
  v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d) (shapeMessage sys)

private theorem pending (sys : System Goldilocks Digest64) (d : Digest64) :
    (afterShape sys d).inner.pending.data.toList =
      (ObserveVk.withCount sys d).inner.pending.data.toList ++ sys.circuits.toList.flatMap payload := by
  have listEq : (sys.circuits.toList.flatMap values).map
      (observeNat (F := Goldilocks) (EF := GoldilocksExt5) (D := Digest64)) =
      (shapeMessage sys).drop 1 := by
    rw [List.map_flatMap]
    rfl
  rw [afterShape, ← ObserveVk.shape_tail, ← listEq, observe_nats _ (by rfl), List.flatMap_assoc]
  rfl


private def Source.bounds : Source → Prop
  | .absolute a => StdRam.APP_BASE ≤ a ∧ a < Goldilocks.order
  | .metadata j => j < 16

private def aligned (m : Mem) (i : Nat) : List Source → List Nat → Prop
  | [], [] => True
  | src :: xs, n :: ns =>
    src.bounds ∧ n < Goldilocks.order ∧ m (src.addr i) = cell n ∧ aligned m i xs ns
  | _, _ => False

private theorem aligned_frame {m m' : Mem} {ns : List Nat} {xs : List Source}
    (app : MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) m m') (a : aligned m ci xs ns) :
    aligned m' ci xs ns := by
  induction xs generalizing ns with
  | nil => cases ns <;> exact a
  | cons x xs ih =>
    cases ns with
    | nil => exact a
    | cons n ns =>
      obtain ⟨safe, small, read, more⟩ := a
      have high : StdRam.APP_BASE ≤ x.addr ci := by
        cases x with
        | absolute addr => exact safe.1
        | metadata j => simp only [Source.addr, StdRam.APP_BASE, Hop3ProdRam.circMeta]; omega
      exact ⟨safe, small, (app _ high).trans read, ih more⟩

private theorem exec_metadata {field value : Nat} {seen : List UInt8}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42) (sub : Hop3B2SubsCode prog b2)
    (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog pc (Source.metadata field).code)
    (ord : pc + 12 < Goldilocks.order) (i : ci < Hop3ProdRam.maxCirc) (j : field < 16)
    (small : value < Goldilocks.order) (len : 72 + seen.length + 8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 12)
      (fun s => stack s.mem sp ∧ s.mem (Hop3ProdRam.t 0) = cell ci ∧
        s.mem (Hop3ProdRam.circMeta + 16*ci + field) = cell value ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encU64 value) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  rw [Source.code] at code
  obtain ⟨load, call⟩ := codeAt_split code (n := 11) rfl
  intro fuel s hp ⟨ss,index,val,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ :=
    exec_vh_loadCmTo (dst := Ram.ARG0) (val := value) i j (by decide) load fuel s hp
      ⟨index,val⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jal (target := observePc) (by decide) (codeAt_head call) f t pt trivial rt
  obtain ⟨j',v,hj,hv,pv,⟨mv,reg⟩,rv⟩ :=
    dirty_test (dirty := 1) (by decide) (codeAt_append_left obs) g u pu
      (by dsimp only; rw [eu, mt, memWrite_ne (by decide), state.dirty]) ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_jmp (target := b2.pushValPc) (by decide)
    (codeAt_head (codeAt_append_right obs)) j' v pv trivial rv
  obtain ⟨l,x,hl,hx,px,⟨sx,cost,next,keep⟩,rx⟩ :=
    apply_value lo hi sub ord small len state k w pw
      ⟨by rw [ew, reg, eu],by rw [ew, mv, eu, mt],ss,budget⟩ rw'
  exact ⟨l,x,by omega,by omega,px,
    ⟨sx,cost,next,fun a ha => keep a (.inr (.inr ha))⟩,rx⟩

private theorem exec_source {x : Source} {value : Nat} {seen : List UInt8}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42) (sub : Hop3B2SubsCode prog b2)
    (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog pc x.code) (ord : pc + x.code.length < Goldilocks.order)
    (i : ci < Hop3ProdRam.maxCirc) (b : x.bounds)
    (small : value < Goldilocks.order) (len : 72 + seen.length + 8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc + x.code.length)
      (fun s => stack s.mem sp ∧ s.mem (Hop3ProdRam.t 0) = cell ci ∧
        s.mem (x.addr ci) = cell value ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ encode value) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  have enc : encode value = Wire.encU64 value := by
    change Wire.encU64 (Goldilocks.ofNat value).toNat = _
    rw [gl_toNat_ofNat_of_lt small]
  rw [enc]
  cases x with
  | metadata field => exact exec_metadata lo hi sub obs code ord i b small len
  | absolute addr =>
    intro fuel s hp ⟨ss,_,val,state,budget⟩ run
    exact exec_observe_addr (addr := addr) (fri := fri) (seen := seen)
      lo hi sub obs code ord b.2 small len fuel s hp
        ⟨ss,by rw [show s.mem addr = cell value from val]; rfl,state,budget⟩ run

private theorem exec_sources {xs : List Source} {ns : List Nat} {seen : List UInt8}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42) (sub : Hop3B2SubsCode prog b2)
    (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog pc (xs.flatMap Source.code))
    (ord : pc + (xs.flatMap Source.code).length < Goldilocks.order)
    (i : ci < Hop3ProdRam.maxCirc) (len : 72 + seen.length + 8*ns.length < 2^32) :
    ExecLeadsS prog pubIo memSize tape pc (pc + (xs.flatMap Source.code).length)
      (fun s => stack s.mem sp ∧ s.mem (Hop3ProdRam.t 0) = cell ci ∧
        aligned s.mem ci xs ns ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8 * (handle s.mem + 208*ns.length) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*ns.length ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ ns.flatMap encode) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  induction xs generalizing pc ns seen with
  | nil =>
    intro fuel s hp ⟨ss,_,matchRows,state,_⟩ run
    cases ns with
    | cons n ns => contradiction
    | nil => exact ⟨fuel,s,le_rfl,le_rfl,hp,
        ⟨ss,le_rfl,by rw [List.flatMap_nil, List.append_nil]; exact state,memAgreeOn_refl⟩,run⟩
  | cons x xs ih =>
    intro fuel s hp ⟨ss,index,matchRows,state,budget⟩ run
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨b,small,val,rest⟩ := matchRows
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
        at code ord budget len ⊢
      obtain ⟨f,t,hf,ht,pt,⟨st,cost,next,keep⟩,rt⟩ :=
        exec_source (fri := fri) (seen := seen) lo hi sub obs (codeAt_append_left code)
          (by omega) i b small (by omega) fuel s hp ⟨ss,index,val,state,by omega⟩ run
      obtain ⟨g,u,hg,hu,pu,⟨su,spent,last,frame⟩,ru⟩ :=
        ih (ns := ns) (seen := seen ++ encode n) (codeAt_append_right code) ord
          (by rw [List.length_append, encode_len]; omega)
          f t pt ⟨st,by rw [keep _ (by decide),index],aligned_frame keep rest,next,by omega⟩ rt
      exact ⟨g,u,by omega,by omega,pu,
        ⟨su,by omega,by rw [← List.append_assoc]; exact last,memAgreeOn_trans keep frame⟩,ru⟩


private def widthFrame (a : Nat) : Prop :=
  a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 ∧ a ≠ Hop3ProdRam.t 1 ∧
  a ≠ Hop3ProdRam.t 2 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4

private theorem width_high {a : Nat} (ha : Hop3ProdRam.circMeta ≤ a) : widthFrame a := by
  unfold widthFrame Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.t Hop3ProdRam.tBase
  unfold Hop3ProdRam.circMeta at ha
  omega

private theorem width_low {a : Nat} (ha : a < 100) : widthFrame a := by
  unfold widthFrame Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.t Hop3ProdRam.tBase
  omega

private theorem width_keeps {a : Nat} (ha : frame a) : widthFrame a := by
  unfold widthFrame Ram.ARG0 Ram.ARG1 Ram.RET0 Hop3ProdRam.t
  unfold frame StdRam.APP_BASE at ha
  omega

private theorem keep_stream {m m' : Mem} {seen : List UInt8}
    (same : ∀ a, a < 100 → m' a = m a) (h : Hop3Phase3Absorbing tape m fri seen) :
    Hop3Phase3Absorbing tape m' fri seen :=
  change_stream h (fun a _ ha => same a (by omega))
    (unchanged h.stream (fun a _ ha => same a (by omega)))

private theorem field_bound {n : Nat} (h : n ≤ 2^32) : n < Goldilocks.order :=
  Nat.lt_of_le_of_lt h (by decide)

/-- The two computed values live in t[1] and t[2]. All five metadata
loads are from this circuit's row, outside the width calculation's writes. -/
private theorem aligned_circuit {m m' : Mem} {c : Circuit Goldilocks}
    {idx : Option Nat} {pref user : Nat}
    (circuit : Hop3CircuitRamInv m fri ci c idx pref user)
    (s2 : m' (Hop3ProdRam.t 1) = cell c.stage2Width)
    (cc : m' (Hop3ProdRam.t 2) = cell c.constraintCount)
    (same : MemAgreeOn widthFrame m m') : aligned m' ci fields (values c) := by
  have cm (off : Nat) :
      m' (Hop3ProdRam.circMeta + 16*ci + off) = m (Hop3ProdRam.circMeta + 16*ci + off) :=
    same _ (width_high (by omega))
  have hp : c.preprocessedHeight ≤ 2^32 := by
    rcases circuit.prep_spec with ⟨zero,_⟩ | ⟨n,_,_,pow,_,small,_⟩
    · rw [zero]; omega
    · rw [pow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have zero := circuit.zeroOff_bound
  have st := circuit.s2w_le
  have degree := circuit.maxDeg_lt
  have pw := circuit.prepW_le
  have mw := circuit.mainW_le
  have gs := circuit.gsize_le
  unfold Hop3ProdRam.maxWidth at st pw mw
  unfold Hop3ProdRam.maxZeros at zero
  have count := circuit.cc_eq
  refine ⟨by rw [Source.bounds]; decide,field_bound (by omega),cc,
    by rw [Source.bounds]; decide,field_bound (by omega),(cm _).trans circuit.cm_maxDeg,
    by rw [Source.bounds]; decide,field_bound hp,(cm _).trans circuit.cm_prepH,
    by rw [Source.bounds]; decide,field_bound (by omega),(cm _).trans circuit.cm_prepW,
    by rw [Source.bounds]; decide,field_bound (by omega),(cm _).trans circuit.cm_mainW,
    by rw [Source.bounds]; decide,field_bound (by omega),s2,
    by rw [Source.bounds]; decide,field_bound (by omega),(cm _).trans circuit.cm_gsize,trivial⟩

private theorem exec_advance (code : CodeAt prog 6796 advance) :
    ExecLeadsP prog pubIo memSize tape 6796 6604
      (fun s => s.mem (Hop3ProdRam.t 0) = cell ci)
      (fun s u => u.mem = memWrite s.mem (Hop3ProdRam.t 0) (cell (ci+1))) := by
  obtain ⟨inc,jump⟩ := codeAt_split code (n := 9) rfl
  intro fuel s hp value run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ :=
    Initialize.exec_inc (a := Hop3ProdRam.t 0) (v := ci) (by decide)
      inc fuel s hp value run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jmp (target := 6604) (by decide) (codeAt_head jump) f t pt trivial rt
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,by rw [eu]; exact mt,ru⟩

private theorem exec_one {c : Circuit Goldilocks} {seen : List UInt8}
    {idx : Option Nat} {pref user : Nat}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42) (sub : Hop3B2SubsCode prog b2)
    (obs : CodeAt prog observePc observeVal)
    (caller : CodeAt prog 6604 loop) (i : ci < Hop3ProdRam.maxCirc)
    (len : 72 + seen.length + 56 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6612 6604
      (fun s => stack s.mem sp ∧ s.mem (Hop3ProdRam.t 0) = cell ci ∧
        Hop3CircuitRamInv s.mem fri ci c idx pref user ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8 * (handle s.mem + 1456) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (Hop3ProdRam.t 0) = cell (ci+1) ∧
        handle u.mem ≤ handle s.mem + 1456 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ payload c) ∧ MemAgreeOn frame s.mem u.mem) := by
  unfold loop at caller
  obtain ⟨_,c1⟩ := codeAt_split caller (n := 8) rfl
  obtain ⟨cw,c2⟩ := codeAt_split c1 (n := 106) rfl
  obtain ⟨cf,ca⟩ := codeAt_split c2 (n := 78) rfl
  intro fuel s hp ⟨ss,index,circuit,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨s2,cc,width⟩,rt⟩ :=
    exec_emitP1VhS2wCc (s2wPc := 6612) (c := c) (prepIdxOpt := idx) (lkpPref := pref)
      (userMax := user) (fri := fri) (by decide) i sub cw fuel s hp ⟨index,circuit⟩ run
  have low (a : Nat) (ha : a < 100) : t.mem a = s.mem a := width _ (width_low ha)
  have t0 : t.mem (Hop3ProdRam.t 0) = cell ci := (width _ (by decide)).trans index
  obtain ⟨g,u,hg,hu,pu,⟨su,cost,next,app⟩,ru⟩ :=
    exec_sources (ns := values c) (seen := seen) (fri := fri) lo hi sub obs cf
      (by decide) i len f t pt
      ⟨(low _ (by decide)).trans ss,t0,aligned_circuit circuit s2 cc width,keep_stream low state,
       by unfold handle; rw [low _ (by decide)]; exact budget⟩ rt
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ :=
    exec_advance (ci := ci) ca g u pu
      (by dsimp only; rw [app _ (by decide),t0]) ru
  have low' (a : Nat) (ha : a < 100) : v.mem a = u.mem a := by
    rw [mv, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  refine ⟨j,v,by omega,by omega,pv,⟨(low' _ (by decide)).trans su,?_,?_,
    keep_stream low' next,?_⟩,rv⟩
  · rw [mv,memWrite_same]
  · unfold handle at cost ⊢
    rw [low' _ (by decide)]
    rw [low _ (by decide)] at cost
    exact cost
  · intro a ha
    rw [mv,memWrite_ne (by unfold Hop3ProdRam.t; unfold frame at ha; omega),
      app _ ha.1,width _ (width_keeps ha)]


private theorem exec_test (code : CodeAt prog 6604 test) {n : Nat}
    (i : ci ≤ n) (cap : n ≤ Hop3ProdRam.maxCirc) :
    ExecLeadsP prog pubIo memSize tape 6604 (if ci = n then 6806 else 6612)
      (fun s => s.mem (Hop3ProdRam.t 0) = cell ci ∧ s.mem Hop3ProdRam.nCirc = cell n)
      (fun s u => u.mem = s.mem) := by
  unfold test at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c2 (n := 3) rfl
  intro fuel s hp ⟨index,count⟩ run
  obtain ⟨f,t,hf,ht,pt,et,rt⟩ := exec_emitLoadAbs (by decide) ca fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head cb) f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitLoadAbs (by decide) cc g u pu trivial ru
  have same : v.mem = s.mem := by rw [ev,eu,et]; rfl
  have exactIndex : v.r0 = v.getReg 2 ↔ ci = n := by
    rw [ev,eu,et]
    simp only [VmState.getReg, VmState.setReg, index, count]
    have hn := Nat.lt_of_le_of_lt cap (by decide : Hop3ProdRam.maxCirc < Goldilocks.order)
    exact ⟨gl_ofNat_inj_of_lt (Nat.lt_of_le_of_lt i hn) hn, fun h => by rw [h]⟩
  obtain ⟨k,w,hk,hw,rw',jump⟩ := exec_beq_split (rs := 2) (target := 6806)
    (by decide) (by decide) (codeAt_head cd) pv rv
  rcases jump with ⟨eq,ew⟩ | ⟨ne,ew⟩
  · exact ⟨k,w,by omega,by omega,by rw [ite_eq_left (exactIndex.mp eq),ew],
      by rw [ew]; exact same,rw'⟩
  · exact ⟨k,w,by omega,by omega,by rw [ite_eq_right (mt exactIndex.mpr ne),ew],
      by rw [ew]; exact same,rw'⟩

theorem keep_phase1 {m n : Nat → GoldilocksExt5} (stable : MemAgreeOn frame m n)
    (h : Hop3Phase1MemInv m sys vkMeta) : Hop3Phase1MemInv n sys vkMeta := by
  apply hop3Phase1MemInv_congr _ h
  intro a ha
  apply stable
  unfold frame StdRam.APP_BASE
  unfold Hop3ProdRam.prepCommit at ha
  omega

private theorem remaining_payload (sys : System Goldilocks Digest64)
    {i : Nat} (hi : i < sys.circuits.size) :
    (sys.circuits.toList.drop i).flatMap payload =
      payload sys.circuits[i] ++ (sys.circuits.toList.drop (i+1)).flatMap payload := by
  have h : i < sys.circuits.toList.length := by simpa using hi
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons, Array.getElem_toList]

private theorem loop_run {seen : List UInt8}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42) (sub : Hop3B2SubsCode prog b2)
    (obs : CodeAt prog observePc observeVal) (code : CodeAt prog 6604 loop)
    (remaining : Nat) (n : ci + remaining = sys.circuits.size)
    (len : 72 + seen.length + 56 * remaining < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6604 6806
      (fun s => stack s.mem sp ∧ s.mem (Hop3ProdRam.t 0) = cell ci ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase3Absorbing tape s.mem sys.fri seen ∧
        8 * (handle s.mem + 1456 * remaining) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (Hop3ProdRam.t 0) = cell sys.circuits.size ∧
        handle u.mem ≤ handle s.mem + 1456 * remaining ∧
        Hop3Phase3Absorbing tape u.mem sys.fri
          (seen ++ (sys.circuits.toList.drop ci).flatMap payload) ∧ MemAgreeOn frame s.mem u.mem) := by
  induction remaining generalizing ci seen with
  | zero =>
    intro fuel s hp ⟨ss,index,p1,state,_⟩ run
    have eq : ci = sys.circuits.size := n
    obtain ⟨f,t,hf,ht,pt,mt,rt⟩ :=
      exec_test (codeAt_append_left code) eq.le p1.ncirc_le
        fuel s hp ⟨index,p1.mem_nCirc⟩ run
    rw [ite_eq_left eq] at pt
    refine ⟨f,t,hf,ht,pt,?_,rt⟩
    dsimp only
    rw [mt,eq,List.drop_eq_nil_of_le (by simp),List.flatMap_nil,List.append_nil]
    rw [eq] at index
    exact ⟨ss,index,le_rfl,state,memAgreeOn_refl⟩
  | succ rem ih =>
    intro fuel s hp ⟨ss,index,p1,state,budget⟩ run
    have lt : ci < sys.circuits.size := by omega
    obtain ⟨f,t,hf,ht,pt,mt,rt⟩ :=
      exec_test (codeAt_append_left code) lt.le p1.ncirc_le
        fuel s hp ⟨index,p1.mem_nCirc⟩ run
    rw [ite_eq_right lt.ne] at pt
    have hc := p1.circuits_ok ci lt
    obtain ⟨g,u,hg,hu,pu,⟨su,inc,cost,pushed,app⟩,ru⟩ :=
      exec_one (fri := sys.fri) (c := sys.circuits[ci])
        (idx := sys.preprocessedIndices.getD ci none)
        (pref := vkMeta.lookupPrefixLens.getD ci sys.circuits[ci].graph.nodes.size)
        (user := vkMeta.userMaxes.getD ci 0) (seen := seen)
        lo hi sub obs code (lt.trans_le p1.ncirc_le) (by omega)
        f t pt (by dsimp only; rw [mt]; exact ⟨ss,index,hc,state,by omega⟩) rt
    rw [mt] at app cost
    have size : (payload sys.circuits[ci]).length = 56 := by
      rw [payload, encoded_length]
      rfl
    obtain ⟨j,v,hj,hv,pv,⟨sv,done,spent,finalState,frame'⟩,rv⟩ :=
      ih (ci := ci+1) (seen := seen ++ payload sys.circuits[ci]) (by omega)
        (by rw [List.length_append,size]; omega)
        g u pu ⟨su,inc,keep_phase1 app p1,pushed,by omega⟩ ru
    exact ⟨j,v,by omega,by omega,pv,⟨sv,done,by omega,
      by rw [remaining_payload sys lt, ← List.append_assoc]; exact finalState,
      memAgreeOn_trans app frame'⟩,rv⟩


private theorem high {m n : Mem} (app : MemAgreeOn frame m n) (base : Nat)
    (valid : Hop3ProdRam.hdrActive ≤ base) (j : Nat) : n (base+j) = m (base+j) := by
  apply app
  unfold frame StdRam.APP_BASE Hop3ProdRam.tBase
  unfold Hop3ProdRam.hdrActive at valid
  omega

private theorem table {m n : Mem} (app : MemAgreeOn frame m n) (base : Nat)
    (valid : Hop3ProdRam.hdrActive ≤ base) (i j : Nat) :
    n (base+i+j) = m (base+i+j) := by
  rw [Nat.add_assoc, high app base valid]

theorem keep_phase2 {m n : Nat → GoldilocksExt5} {pre : BatchPreamble Goldilocks Digest64}
    (app : MemAgreeOn frame m n)
    (p : Hop3Phase2MemInv m sys pre) : Hop3Phase2MemInv n sys pre := by
  refine ⟨p.shards_pos,p.shards_le,p.fixedActive_ok,?_,?_,p.msgs_le,p.totalClaims_le,p.totalClaimVals_le,?_,?_,?_,?_,?_⟩
  · rw [app _ (by unfold frame; decide), p.mem_nShards]
  · rw [app _ (by unfold frame; decide), p.mem_nMsgs]
  · rw [app _ (by unfold frame; decide), p.mem_totalClaims]
  · intro i hi
    rw [high app Hop3ProdRam.claimArgoff (by decide)]
    exact p.claimArgoff_ok i hi
  · intro i hi
    rw [high app Hop3ProdRam.claimArglen (by decide)]
    exact p.claimArglen_ok i hi
  · intro s hs
    have com := table app Hop3ProdRam.hdrS1Com (by decide)
    have active := table app Hop3ProdRam.hdrActive (by decide)
    have deg := table app Hop3ProdRam.hdrLogDeg (by decide)
    have cnt := high app Hop3ProdRam.hdrNAct (by decide)
    simpa only [DigestLimbsAt, Nat.add_assoc (Hop3ProdRam.hdrS1Com + 16*s),
      com, active, deg, cnt] using p.shards_ok s hs
  · intro j hj
    rw [high app Hop3ProdRam.claimVals (by decide)]
    exact p.claimVals_ok j hj

private theorem payload_size (cs : List (Circuit Goldilocks)) :
    (cs.flatMap payload).length = 56 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have len : (payload c).length = 56 := by rw [payload,encoded_length]; rfl
    rw [List.flatMap_cons, List.length_append, len, ih, List.length_cons]
    omega

private theorem count_size {m : Mem} (p : Hop3Phase1MemInv m sys vkMeta) (d : Digest64) :
    (ObserveVk.withCount sys d).inner.pending.data.toList.length = 96 := by
  rw [ObserveVk.count_pending p.ncirc_le, List.length_append, ObserveVk.pending_length]
  rfl

private theorem drive (lo : 10 ≤ sp) (hi : sp + 5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (caller : CodeAt prog 6598 main) :
    ExecLeadsP prog pubIo memSize tape 6598 6806
      (fun s => stack s.mem sp ∧ Hop3Phase1MemInv s.mem sys vkMeta ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (ObserveVk.withCount sys d).inner.pending.data.toList ∧
        8 * (handle s.mem + 1456 * sys.circuits.size) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (Hop3ProdRam.t 0) = cell sys.circuits.size ∧
        handle u.mem ≤ handle s.mem + 1456 * sys.circuits.size ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (afterShape sys d).inner.pending.data.toList ∧
        MemAgreeOn frame s.mem u.mem) := by
  obtain ⟨first,rest⟩ := codeAt_split caller (n := 6) rfl
  intro fuel s hp ⟨ss,p1,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨mt,_⟩,rt⟩ := Initialize.exec_set
    (a := Hop3ProdRam.t 0) (v := 0) (by decide) first fuel s hp trivial run
  have low (a : Nat) (ha : a < 100) : t.mem a = s.mem a := by
    rw [mt,memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  have app : MemAgreeOn frame s.mem t.mem := by
    intro a ha
    rw [mt,memWrite_ne (by unfold Hop3ProdRam.t; unfold frame at ha; omega)]
  have len : 72 + (ObserveVk.withCount sys d).inner.pending.data.toList.length +
      56 * sys.circuits.size < 2^32 := by
    rw [count_size p1]
    have cap := p1.ncirc_le
    unfold Hop3ProdRam.maxCirc at cap
    omega
  obtain ⟨g,u,hg,hu,pu,⟨su,last,cost,full,fu⟩,ru⟩ :=
    loop_run (sys := sys) (vkMeta := vkMeta) (ci := 0)
      (seen := (ObserveVk.withCount sys d).inner.pending.data.toList) lo hi sub obs rest
      sys.circuits.size (Nat.zero_add _) len f t pt
      ⟨(low _ (by decide)).trans ss,by rw [mt,memWrite_same],keep_phase1 app p1,keep_stream low state,
       by unfold handle; rw [low _ (by decide)]; exact budget⟩ rt
  unfold handle at cost
  rw [low _ (by decide)] at cost
  rw [List.drop_zero] at full
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨su,last,cost,by rw [pending]; exact full,memAgreeOn_trans app fu⟩,ru⟩

end Shape

theorem Shape.keep_claims {m n : Nat → GoldilocksExt5} {hs : Array (ShardHeader Goldilocks Digest64)}
    (app : MemAgreeOn Shape.frame m n) (tables : Hop3Phase2ClaimsAt m hs) :
    Hop3Phase2ClaimsAt n hs := by
  apply tables.congr
  intro a ha
  apply app
  unfold Shape.frame StdRam.APP_BASE Hop3ProdRam.tBase
  have h := ha.1
  unfold Hop3ProdRam.claimsOff at h
  omega

/-- The later message observer can use the same offsets and argument cells. -/
theorem Shape.keep_messages {m n : Nat → GoldilocksExt5} {msgs : Array (BatchMessage Goldilocks)}
    (app : MemAgreeOn Shape.frame m n) (tables : Hop3Phase2MessagesAt m msgs) :
    Hop3Phase2MessagesAt n msgs := by
  apply tables.congr
  intro a ha
  apply app
  unfold Shape.frame StdRam.APP_BASE Hop3ProdRam.tBase
  have h := ha.1
  unfold Hop3ProdRam.msgArgoff at h
  omega

/-- The 96 initial pending bytes grow by exactly seven little-endian
field words per circuit. The 72-byte round and state prefix is part of
the streaming buffer but not the challenger's pending byte count. -/
theorem Shape.buffer {m : Nat → GoldilocksExt5}
    (p1 : Hop3Phase1MemInv m sys vkMeta)
    (state : Hop3Phase3Absorbing tape m sys.fri (Shape.afterShape sys d).inner.pending.data.toList) :
    (Shape.afterShape sys d).inner.pending.size = 96 + 56 * sys.circuits.size ∧
    (168 + 56 * sys.circuits.size ≤ 1960) ∧
    m Ram.BLK_TOTAL_BYTES =
      GoldilocksExt5.embed (Goldilocks.ofNat (168 + 56 * sys.circuits.size)) ∧
    m Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat
      ((168 + 56 * sys.circuits.size - 128 * b2NumFull (168 + 56 * sys.circuits.size)) / 8)) ∧
    m Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) := by
  have len : (Shape.afterShape sys d).inner.pending.data.toList.length =
      96 + 56 * sys.circuits.size := by
    rw [Shape.pending, List.length_append, Shape.count_size p1, Shape.payload_size,
      Array.length_toList]
  have total : (observationPrefix sys.fri ++
      (Shape.afterShape sys d).inner.pending.data.toList).length = 168 + 56 * sys.circuits.size := by
    rw [List.length_append,prefix_length,len,← Nat.add_assoc]
  obtain ⟨_,_,bytes,_,_,words,offset,_⟩ := state.stream
  rw [total] at bytes words offset
  have cap := p1.ncirc_le
  unfold Hop3ProdRam.maxCirc at cap
  refine ⟨?_,by omega,bytes,words,?_⟩
  · rw [Array.length_toList] at len
    exact len
  · have aligned : (168 + 56 * sys.circuits.size -
        128 * b2NumFull (168 + 56 * sys.circuits.size)) % 8 = 0 := by omega
    rw [aligned] at offset
    exact offset

/-- Execute the loop on the checked program. The stack is restored and
the live index t[0] equals the circuit count on the terminating branch. -/
theorem ProductionRom.observe_shape (ok : ProductionRom.checkShape prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 5 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 6598 6806
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (ObserveVk.withCount sys d).inner.pending.data.toList ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 1456 * sys.circuits.size) + 8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 1456 * sys.circuits.size ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (Shape.afterShape sys d).inner.pending.data.toList ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  obtain ⟨prev,caller⟩ := Bool.and_eq_true_iff.mp ok
  simp only [ProductionRom.checkVkAuth, ProductionRom.checkVk, ProductionRom.checkObserve,
    Bool.and_eq_true, checkAt_iff] at prev
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨base,_⟩,obs⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := prev
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked base
  exact Shape.drive (sys := sys) (vkMeta := vkMeta) (d := d) lo hi sub obs (checkAt_iff.mp caller)

private theorem kept_earlier {a : Nat} (h : ObserveVk.authFrame a) : Shape.frame a := by
  have t := h.1.2.2.2.2.2.1
  exact ⟨h.1.1, by omega⟩

private theorem keep_digest {m n : Nat → GoldilocksExt5} {base : Nat}
    (app : MemAgreeOn Shape.frame m n) (lo : StdRam.APP_BASE ≤ base)
    (hi : base + 16 ≤ Hop3ProdRam.tBase) (h : DigestLimbsAt m base d) :
    DigestLimbsAt n base d := by
  apply ObserveVk.digest_preserved _ h
  exact fun i lim => app _ ⟨by omega,by omega⟩

/-- Handle allowance from the start of key hashing through the seven
observations per circuit. -/
def Shape.handleBudget (n : Nat) := ObserveVk.handleBudget n + 1456*n

/-- On the production ROM all observations through the circuit loop use
the authenticated system. The live stack, both public digest buffers,
the computed key digest and the preamble are retained for subsequent code. -/
theorem ProductionRom.through_shape_with_tables {innerVk : Digest64}
    (ok : ProductionRom.checkShape prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3624 6806
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + Shape.handleBudget sys.circuits.size) + 8 <
          Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk innerVk ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2ClaimsAt u.mem pre.headers ∧
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7VkAuthDigest64 sys vkMeta = innerVk ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk innerVk ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          u.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri
            (Shape.afterShape sys (v7VkDigest64 sys vkMeta)).inner.pending.data.toList ∧
          u.mem Ram.BLK_TOTAL_BYTES =
            GoldilocksExt5.embed (Goldilocks.ofNat (168 + 56 * sys.circuits.size)) ∧
          u.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat +
            Shape.handleBudget sys.circuits.size ∧
          MemAgreeOn ObserveVk.authFrame s.mem u.mem) := by
  intro fuel s hp ⟨ss,budget,input,inner,claim⟩ run
  unfold Shape.handleBudget at budget
  obtain ⟨f,t,hf,ht,pt,⟨pre,rows,tables,p2,p1,active,auth,claimOk,iv,cv,vk,st,state,_,_,_,cost,ft⟩,rt⟩ :=
    ProductionRom.through_vk_auth_with_tables (sys := sys) (vkMeta := vkMeta) (innerVk := innerVk)
      (claimDig := claimDig) (Bool.and_eq_true_iff.mp ok).1 lo hi fuel s hp
      ⟨ss,room_left budget,input,inner,claim⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,index,spent,observed,fu⟩,ru⟩ :=
    ProductionRom.observe_shape (sys := sys) (vkMeta := vkMeta) (d := v7VkDigest64 sys vkMeta)
      ok lo (by omega) f t pt ⟨st,p1,state,room_right budget cost⟩ rt
  have preserved := Shape.keep_phase1 fu p1
  obtain ⟨_,_,total,_,offset⟩ := Shape.buffer preserved observed
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨pre,Shape.keep_claims fu rows,Shape.keep_messages fu tables,
      Shape.keep_phase2 fu p2,preserved,active,auth,claimOk,
      keep_digest fu (by decide) (by decide) iv, keep_digest fu (by decide) (by decide) cv,
      keep_digest fu (by decide) (by decide) vk,su,index,observed,total,offset,
      total_bound cost spent,fun a ha => (fu a (kept_earlier ha)).trans (ft a ha)⟩,ru⟩

/-- The earlier postcondition follows by projecting away the claim index tables. -/
theorem ProductionRom.through_shape {innerVk : Digest64}
    (ok : ProductionRom.checkShape prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3624 6806
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + Shape.handleBudget sys.circuits.size) + 8 <
          Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk innerVk ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7VkAuthDigest64 sys vkMeta = innerVk ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk innerVk ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          u.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat sys.circuits.size) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri
            (Shape.afterShape sys (v7VkDigest64 sys vkMeta)).inner.pending.data.toList ∧
          u.mem Ram.BLK_TOTAL_BYTES =
            GoldilocksExt5.embed (Goldilocks.ofNat (168 + 56 * sys.circuits.size)) ∧
          u.mem Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat +
            Shape.handleBudget sys.circuits.size ∧
          MemAgreeOn ObserveVk.authFrame s.mem u.mem) := by
  intro fuel s hp init run
  obtain ⟨f, t, hf, ht, pt, ⟨pre, _, post⟩, rt⟩ :=
    ProductionRom.through_shape_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      (innerVk := innerVk) ok lo hi fuel s hp init run
  exact ⟨f, t, hf, ht, pt, ⟨pre, post⟩, rt⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shape.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.keep_phase1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shape.keep_phase1

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.keep_phase2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shape.keep_phase2

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.keep_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shape.keep_claims

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.keep_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shape.keep_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Shape.buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Shape.buffer

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_shape

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_shape_with_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_shape

end Cryptix.CertiWHIR.Exec.Hop3Rom
