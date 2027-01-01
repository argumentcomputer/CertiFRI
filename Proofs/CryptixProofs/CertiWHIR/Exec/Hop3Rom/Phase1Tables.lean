import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Lookups

/-! # First production circuit through the lookup tables

Execute the header, typed nodes, zero constraints, lookups and argument
loops in sequence. Each stage supplies the cursor and cell invariants for
the next on a single accepting tape. Stage-two variable references still
require the later column scan.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private Entry.beforeCount Entry.keep_fri Entry.keep_digest Entry.keep_pow
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry
open private Nodes.Table.degrees Nodes.move_cell Nodes.t Nodes.regular
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Zeros.initFrame Zeros.headerFrame Zeros.bodyFrame Zeros.t Zeros.cm
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros
open private Lookups.loopFrame Lookups.t
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Lookups

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {fri : FriParams} {start count n user last : Nat} {key claim : Digest64}
  {xs : Array (Node Goldilocks)} {zs : Array Nat} {ls : Array Lookup}
  {h : P1CircHeaderRes}

namespace Tables

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (i : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat i)
private abbrev t := Hop3ProdRam.t
private abbrev cm (off : Nat) := Hop3ProdRam.circMeta + 16*0 + off

private theorem node_low (a : Nat) (lo : Zeros.protectedRam a) (hi : a < Hop3ProdRam.nodeMeta)
    (safe : ¬ (t 13 ≤ a ∧ a < t 20)) (idx : a ≠ t 12) (cnt : a ≠ t 2) :
    Nodes.rangeFrame 0 0 xs.size 0 n a := by
  unfold Nodes.rangeFrame Nodes.frame Nodes.regular Nodes.t
  unfold Zeros.protectedRam at lo
  unfold Hop3ProdRam.nodeMeta at hi
  unfold t Hop3ProdRam.t at safe idx cnt
  unfold Hop3ProdRam.t Hop3ProdRam.nodeMeta Hop3ProdRam.constPool
  omega

private theorem zero_low (a : Nat) (lo : Zeros.protectedRam a)
    (hi : a < Hop3ProdRam.zeros) (safe : ¬ (t 10 ≤ a ∧ a ≤ t 15)) (idx : a ≠ t 3)
    (off : a ≠ cm CmOff.ZERO_OFF) (len : a ≠ cm CmOff.ZERO_LEN)
    (deg : a ≠ cm CmOff.USER_MAX) :
    Zeros.frame 0 0 (0+zs.size) a := by
  refine ⟨⟨⟨lo,off,len,?_,?_⟩,?_⟩,⟨lo,idx,?_,?_⟩,deg⟩
  all_goals unfold t Hop3ProdRam.t at safe
  all_goals try unfold Zeros.t Hop3ProdRam.t
  all_goals omega

private theorem lookup_low (a : Nat) (lo : Zeros.protectedRam a)
    (hi : a < Hop3ProdRam.lkpMeta) (safe : ¬ (t 10 ≤ a ∧ a ≤ t 18))
    (r : a ≠ t 4) (arg : a ≠ t 5) (off : a ≠ cm CmOff.LKP_OFF) (len : a ≠ cm CmOff.LKP_LEN) :
    Lookups.frame 0 0 (0+ls.size) 0 last a := by
  refine ⟨⟨lo,off,len,?_,?_⟩,⟨lo,r,arg,?_,?_,?_,?_⟩⟩
  all_goals unfold t Hop3ProdRam.t at safe
  all_goals unfold Hop3ProdRam.lkpMeta at hi
  all_goals try unfold Zeros.t Hop3ProdRam.t
  all_goals try unfold Lookups.t Hop3ProdRam.t
  all_goals try unfold Hop3ProdRam.lkpMeta
  all_goals try unfold Hop3ProdRam.lkpArgs
  all_goals omega

private theorem node_keep {a b : Mem}
    (input : Entry.First a start key claim fri count h)
    (nodes : Nodes.Done b 0 n h xs) (app : MemAgreeOn (Nodes.rangeFrame 0 0 xs.size 0 n) a b) :
    b (t 0) = cell 0 ∧ b (t 1) = cell 0 ∧ b (t 3) = cell 0 ∧
    b (cm CmOff.NODE_LEN) = cell xs.size ∧ Nodes.Degrees b 0 xs.size := by
  have low (i : Nat) (small : i < 6) (ne : i ≠ 2) : b (t i) = cell 0 := by
    rw [app _ (node_low _ (by unfold Zeros.protectedRam StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta; omega)
      (by unfold t Hop3ProdRam.t; omega) (by unfold t Hop3ProdRam.t; omega) (by unfold t Hop3ProdRam.t; omega))]
    exact input.cursors i small
  refine ⟨low 0 (by decide) (by decide),low 1 (by decide) (by decide),low 3 (by decide) (by decide),
    ?_,Nodes.Table.degrees nodes.cells⟩
  rw [app _ (node_low _ (by unfold Zeros.protectedRam; decide) (by decide) (by decide) (by decide) (by decide))]
  rw [nodes.length]
  unfold cell
  rw [gl_ofNat_toNat]
  exact input.ready.header.node_len

private theorem lookup_input {a b c : Mem}
    (input : Entry.First a start key claim fri count h)
    (nodes : MemAgreeOn (Nodes.rangeFrame 0 0 xs.size 0 n) a b)
    (zeros : MemAgreeOn (Zeros.frame 0 0 (0+zs.size)) b c) :
    c (t 0) = cell 0 ∧ c (cm CmOff.LKP_PREF) = cell h.lkpPrefRaw.toNat ∧
    c (t 4) = cell 0 ∧ c (t 5) = cell 0 := by
  have same (i : Nat) (le : i < 6) (a2 : i ≠ 2) (a3 : i ≠ 3) : c (t i) = cell 0 := by
    have bound : Zeros.protectedRam (t i) := by
      unfold Zeros.protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE
      omega
    have nh : t i < Hop3ProdRam.nodeMeta := by
      unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta; omega
    have zh : t i < Hop3ProdRam.zeros := nh.trans (by decide)
    have prior (k : Nat) : t i ≠ cm k := by
      unfold t Hop3ProdRam.t Hop3ProdRam.tBase cm Hop3ProdRam.circMeta; omega
    rw [zeros _ (zero_low _ bound zh (by unfold t Hop3ProdRam.t; omega)
        (by unfold t Hop3ProdRam.t; omega) (prior _) (prior _) (prior _)),
      nodes _ (node_low _ bound nh (by unfold t Hop3ProdRam.t; omega)
        (by unfold t Hop3ProdRam.t; omega) (by unfold t Hop3ProdRam.t; omega))]
    exact input.cursors i le
  refine ⟨same 0 (by decide) (by decide) (by decide),?_,
    same 4 (by decide) (by decide) (by decide),same 5 (by decide) (by decide) (by decide)⟩
  rw [zeros _ (zero_low _ (by unfold Zeros.protectedRam; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    nodes _ (node_low _ (by unfold Zeros.protectedRam; decide)
      (by decide) (by decide) (by decide) (by decide))]
  unfold cell
  rw [gl_ofNat_toNat]
  exact input.ready.header.lookup_pref

/-- State used by the following stage-two width and degree checks.
The header is retained at its original heap. Its persistent data and
all decoded tables are related to the current heap. -/
structure First (m : Mem) (start : Nat) (key claim : Digest64) (fri : FriParams)
    (count : Nat) (h : P1CircHeaderRes) (xs : Array (Node Goldilocks)) (n : Nat)
    (zs : Array Nat) (user : Nat) (ls : Array Lookup) (last : Nat) : Prop where
  live : Entry.Live m start key claim fri count
  node_len : xs.size = h.nodeLenRaw.toNat
  node_bound : 0 + xs.size ≤ Hop3ProdRam.maxNodes
  prefix_bound : h.lkpPrefRaw.toNat ≤ xs.size
  constants : n ≤ Hop3ProdRam.maxConsts
  index : m (t 0) = cell 0
  cursor : m (t 1) = cell 0
  const_next : m (t 2) = cell n
  ranked : m (t 6) = cell h.rankedNext
  user_tmp : m (t 13) = cell user
  group : m (cm CmOff.LKP_GSIZE) = cell h.gsize
  count_cell : m (cm CmOff.NODE_LEN) = cell xs.size
  prefix_cell : m (cm CmOff.LKP_PREF) = cell h.lkpPrefRaw.toNat
  group_pos : 1 ≤ h.gsize
  group_le : h.gsize ≤ 8
  nodes : Nodes.Table m 0 n xs
  zeros : Zeros.Done m 0 0 xs.size user zs
  lookups : Lookups.Done m 0 0 0 last h.lkpPrefRaw.toNat ls
  header : ∃ a : Mem, Entry.First a start key claim fri count h ∧
    ∀ off, off < 16 → (off < 8 ∨ off = 12 ∨ off = 14 ∨ off = 15) → m (cm off) = a (cm off)

private theorem preserve_zeros {a b : Mem}
    (input : Zeros.Done a 0 0 xs.size user zs)
    (app : MemAgreeOn (Lookups.frame 0 0 (0+ls.size) 0 last) a b) :
    Zeros.Done b 0 0 xs.size user zs := by
  have same (i : Nat) (bound : i < 16) (lo : i ≠ CmOff.LKP_OFF) (hi : i ≠ CmOff.LKP_LEN) :
      b (cm i) = a (cm i) := by
    unfold CmOff.LKP_OFF at lo
    unfold CmOff.LKP_LEN at hi
    apply app
    apply lookup_low <;> unfold cm Hop3ProdRam.circMeta <;>
      simp only [Zeros.protectedRam,StdRam.APP_BASE,Hop3ProdRam.lkpMeta,t,Hop3ProdRam.t,
        Hop3ProdRam.tBase,CmOff.LKP_OFF,CmOff.LKP_LEN] <;> omega
  refine ⟨input.span,input.max_lt,(same _ (by decide) (by decide) (by decide)).trans input.zero_off,
    (same _ (by decide) (by decide) (by decide)).trans input.zero_len,
    (same _ (by decide) (by decide) (by decide)).trans input.max_cell,?_,?_⟩
  · exact (app _ (lookup_low _ (by unfold Zeros.protectedRam; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans input.cursor
  · intro j hj
    have lim := input.span
    unfold Hop3ProdRam.maxZeros at lim
    obtain ⟨ref,pos⟩ := input.cells j hj
    refine ⟨ref,(app _ ?_).trans pos⟩
    apply lookup_low <;>
      simp only [Zeros.protectedRam,StdRam.APP_BASE,Hop3ProdRam.zeros,Hop3ProdRam.lkpMeta,t,
        Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,CmOff.LKP_OFF,CmOff.LKP_LEN] <;> omega

private theorem persistent {a b c u : Mem}
    (nodes : MemAgreeOn (Nodes.rangeFrame 0 0 xs.size 0 n) a b)
    (zeros : MemAgreeOn (Zeros.frame 0 0 (0+zs.size)) b c)
    (look : MemAgreeOn (Lookups.frame 0 0 (0+ls.size) 0 last) c u)
    (x : Nat) (hx : Zeros.protectedRam x)
    (early : x < t 2 ∨ x = t 6 ∨ (cm 0 ≤ x ∧ x < cm 8) ∨
      x = cm 12 ∨ x = cm 14 ∨ x = cm 15) :
    u x = a x := by
  unfold cm t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta at early
  refine (look _ ?_).trans ((zeros _ ?_).trans (nodes _ ?_))
  · apply lookup_low _ hx <;>
      simp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,Hop3ProdRam.lkpMeta,
        CmOff.LKP_OFF,CmOff.LKP_LEN] <;> omega
  · apply zero_low _ hx <;>
      simp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,Hop3ProdRam.zeros,
        CmOff.ZERO_OFF,CmOff.ZERO_LEN,CmOff.USER_MAX] <;> omega
  · apply node_low _ hx <;>
      simp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.nodeMeta] <;> omega

private theorem preserve_live {a u : Mem}
    (p : Entry.Live a start key claim fri count)
    (same : ∀ x, Zeros.protectedRam x → x < t 2 → u x = a x) :
    Entry.Live u start key claim fri count := by
  have kept : MemAgreeOn Entry.beforeCount a u := by
    intro x hx
    exact same _ (.inr (.inr hx.1)) (hx.2.trans (by decide))
  exact ⟨(same _ (.inr (.inl rfl)) (by decide)).trans p.mem_sp,
    (same _ (.inl (.inl rfl)) (by decide)).trans p.mem_b2Next,
    Entry.keep_digest kept (by decide) (by decide) p.pubInnerVk_ok,
    Entry.keep_digest kept (by decide) (by decide) p.pubClaimDig_ok,
    Entry.keep_fri kept p.fri_ok,Entry.keep_pow kept p.pow2_ok,p.ncirc_pos,p.ncirc_le,
    (same _ (by unfold Zeros.protectedRam; decide) (by decide)).trans p.mem_nCirc⟩

private theorem preserve_nodes {b c u : Mem} (p : Nodes.Done b 0 n h xs)
    (zeros : MemAgreeOn (Zeros.frame 0 0 (0+zs.size)) b c)
    (look : MemAgreeOn (Lookups.frame 0 0 (0+ls.size) 0 last) c u) :
    Nodes.Table u 0 n xs := by
  have same (i : Nat) (lo : Hop3ProdRam.nodeMeta ≤ i) (hi : i < Hop3ProdRam.zeros) :
      u i = b i := by
    have hh : i < Hop3ProdRam.lkpMeta := hi.trans (by decide)
    unfold Hop3ProdRam.nodeMeta at lo
    have addr : Zeros.protectedRam i := by unfold Zeros.protectedRam StdRam.APP_BASE; omega
    refine (look _ ?_).trans (zeros _ ?_)
    · apply lookup_low _ addr hh <;>
        simp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,
          CmOff.LKP_OFF,CmOff.LKP_LEN] <;> omega
    · apply zero_low _ addr hi <;>
        simp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,cm,Hop3ProdRam.circMeta,
          CmOff.ZERO_OFF,CmOff.ZERO_LEN,CmOff.USER_MAX] <;> omega
  intro j hj
  have cap := p.span
  unfold Hop3ProdRam.maxNodes at cap
  obtain ⟨degree,valid,literal⟩ := p.cells j hj
  dsimp only
  rw [same _ (by omega) (by unfold Hop3ProdRam.nodeMeta Hop3ProdRam.zeros; omega)]
  refine ⟨degree,Nodes.move_cell valid literal le_rfl ?_⟩
  intro i hi
  have nc := p.constants
  unfold Hop3ProdRam.maxConsts at nc
  apply same
  · unfold Hop3ProdRam.nodeMeta Hop3ProdRam.constPool; omega
  · unfold Hop3ProdRam.constPool Hop3ProdRam.zeros; omega

private theorem assemble {a b c u : Mem} (input : Entry.First a start key claim fri count h)
    (nodes : Nodes.Done b 0 n h xs) (nf : MemAgreeOn (Nodes.rangeFrame 0 0 xs.size 0 n) a b)
    (zeros : Zeros.Done c 0 0 xs.size user zs) (tmp : c (t 13) = cell user)
    (zf : MemAgreeOn (Zeros.frame 0 0 (0+zs.size)) b c)
    (look : Lookups.Done u 0 0 0 last h.lkpPrefRaw.toNat ls)
    (lf : MemAgreeOn (Lookups.frame 0 0 (0+ls.size) 0 last) c u) :
    First u start key claim fri count h xs n zs user ls last := by
  have keep := persistent nf zf lf
  have metadata (i : Nat) (valid : i < 8 ∨ i = 12 ∨ i = 14 ∨ i = 15) :
      u (cm i) = a (cm i) := by
    apply keep
    · unfold Zeros.protectedRam cm Hop3ProdRam.circMeta StdRam.APP_BASE; omega
    · unfold cm; omega
  have keepCursor (i : Nat) (lim : i < 2) : u (t i) = cell 0 :=
    (keep _ (by unfold Zeros.protectedRam t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE; omega)
        (.inl (by unfold t Hop3ProdRam.t; omega))).trans (input.cursors i (by omega))
  have parsed := input.ready.header
  refine ⟨preserve_live input.ready.live (fun i lo hi => keep i lo (.inl hi)),nodes.length,nodes.span,
    by rw [nodes.length]; exact input.prefix_bound,nodes.constants,
    keepCursor 0 (by decide),keepCursor 1 (by decide),?_,
    (keep _ (by unfold Zeros.protectedRam; decide) (.inr (.inl rfl))).trans parsed.rank,
    (lf _ (by
      unfold Lookups.frame Zeros.headerFrame Lookups.loopFrame Zeros.protectedRam Zeros.cm
        Zeros.t Lookups.t t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta
        Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs StdRam.APP_BASE CmOff.LKP_OFF CmOff.LKP_LEN
      omega)).trans tmp,
    (metadata _ (by decide)).trans parsed.group,?_,?_,parsed.group_pos,parsed.group_le,
    preserve_nodes nodes zf lf,preserve_zeros zeros lf,look,a,input,fun i _ hi => metadata i hi⟩
  · rw [lf _ (lookup_low _ (by unfold Zeros.protectedRam; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      zf _ (zero_low _ (by unfold Zeros.protectedRam; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))]
    exact nodes.counter
  · rw [metadata _ (by decide),nodes.length]
    unfold cell
    rw [gl_ofNat_toNat]
    exact parsed.node_len
  · rw [metadata _ (by decide)]
    unfold cell
    rw [gl_ofNat_toNat]
    exact parsed.lookup_pref

end Tables

/-- On the first circuit all three table cursors start at zero. The
checked caller supplies every ordinary span bound, including the node
count and the number of arguments in each lookup. -/
theorem ProductionRom.first_tables (ok : ProductionRom.checkLookups prog = true) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1160 2847
      (fun s => Hop3StartupRamInv s.mem start key claim fri)
      (fun _ u => ∃ count h xs n zs user ls last,
        Tables.First u.mem start key claim fri count h xs n zs user ls last) := by
  intro f s hp init run
  have zeroCheck := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨g,b,hg,hb,pb,⟨count,h,n,xs,a,entry,nodes,_,nf⟩,rb⟩ :=
    ProductionRom.first_nodes (romB2Start := start) (innerVk := key) (claimDig := claim)
      (fri := fri) (Bool.and_eq_true_iff.mp zeroCheck).1 f s hp init run
  obtain ⟨j,c,hj,hc,pc,⟨zs,user,zeros,tmp,zf⟩,rc⟩ :=
    ProductionRom.decode_zeros_with_user (ci := 0) (cursor := 0) zeroCheck (by decide)
      nodes.span (by decide) g b pb (Tables.node_keep entry nodes nf) rb
  obtain ⟨k,u,hk,hu,pu,⟨ls,last,_,look,lf⟩,ru⟩ :=
    ProductionRom.decode_lookups (ci := 0) (cursor := 0) (argStart := 0)
      ok (by decide) (entry.prefix_bound.trans entry.node_bound)
      (by decide) (by decide) j c pc (Tables.lookup_input entry nf zf) rc
  exact ⟨k,u,hk.trans (hj.trans hg),hb.trans (hc.trans hu),pu,
    ⟨count,h,xs,n,zs,user,ls,last,Tables.assemble entry nodes nf zeros tmp zf look lf⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.first_tables

end Cryptix.CertiWHIR.Exec.Hop3Rom
