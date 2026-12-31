import CryptixProofs.CertiAkita.V7SupportProgram
import CryptixProofs.CertiAkita.V7Merkle

/-! Track actual base-field entries through grouped leaves and Merkle checks. -/

noncomputable section
namespace Cryptix.CertiAkita.V7.Support

open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)
open scoped Classical
namespace Rows

open Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO
open Cryptix.CertiFRI.P3.Pruned
open GoldilocksExt5 (starkModel)

abbrev Row := Array Fp5Model
abbrev Pile := Array (Array Row)
abbrev H (α : Type) := OracleComp (HashOnlyAnswer Fp5Model Digest64) α

def Ground (x : Fp5Model) := ∃ y, x = V7.Merkle.base y

def Base (r : Row) := ∀ x ∈ r.toList, Ground x
def Plain (rs : List Row) := ∀ r ∈ rs, Base r
def Opened (xs : Pile) := ∀ rs ∈ xs.toList, Plain rs.toList

def Query : FSQuery Empty (fun _ => PUnit) V7.Merkle.Query → Prop
  | .other (.rows xs) => Base xs
  | _ => True

variable {α β : Type}

def Keeps (post : α → Prop) : H α → Prop
  | .pure a => post a
  | .queryBind q k => Query q ∧ ∀ a, Keeps post (k a)

theorem Keeps.bind {pre : α → Prop} {post : β → Prop} {u : H α} {k : α → H β}
    (initial : Keeps pre u) (next : ∀ x, pre x → Keeps post (k x)) :
    Keeps post (u.bind k) := by
  induction u with
  | pure a => exact next a initial
  | queryBind q g ih => exact ⟨initial.1,fun a => ih a (initial.2 a)⟩

theorem Keeps.thenOnly {pre : α → Prop} {u : H α} {k : α → H β}
    (initial : Keeps pre u) (next : ∀ x, pre x → Only Query (k x)) :
    Only Query (u.bind k) := by
  induction u with
  | pure a => exact next a initial
  | queryBind q g ih => exact ⟨initial.1,fun a => ih a (initial.2 a)⟩

theorem constant {u : H α} (h : Only Query u) (x : Prop) (hx : x) : Keeps (fun _ => x) u := by
  induction u with
  | pure => exact hx
  | queryBind q g ih => exact ⟨h.1,fun a => ih a (h.2 a)⟩

theorem mapped {l : List α} {f : α → H β} {p : β → Prop}
    (each : ∀ x ∈ l, Keeps p (f x)) :
    Keeps (fun xs => ∀ y ∈ xs, p y) (mapM_oc f l) := by
  induction l with
  | nil => change ∀ y ∈ ([] : List β), p y;simp
  | cons x xs ih =>
    rw [mapM_oc.eq_def]
    apply Keeps.bind (each x List.mem_cons_self)
    intro a ha
    apply Keeps.bind (ih (List.forall_mem_cons.mp each).2)
    intro ys hys
    exact List.forall_mem_cons.mpr ⟨ha,hys⟩

theorem mapOnly {l : List α} {f : α → H β} (each : ∀ x ∈ l, Only Query (f x)) :
    Only Query (mapM_oc f l) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rw [mapM_oc.eq_def]
    apply Only.bind (each x List.mem_cons_self)
    exact fun _ => Only.bind (ih (List.forall_mem_cons.mp each).2) fun _ => trivial

theorem allOnly {l : List (H Bool)} (each : ∀ u ∈ l, Only Query u) :
    Only Query (allM l) := by
  induction l with
  | nil => trivial
  | cons u us ih =>
    rw [allM]
    apply Only.bind (each u List.mem_cons_self)
    rintro (_|_)
    · trivial
    · exact ih (List.forall_mem_cons.mp each).2

variable {rs : List Row}

theorem group (dims : List Dimensions) (height : ℕ) (rows : Plain rs) :
    ∀ x ∈ groupRows dims rs height, Ground x := by
  induction dims generalizing rs with
  | nil => simp [groupRows]
  | cons d ds ih =>
    cases rs with
    | nil => simp [groupRows]
    | cons r rs =>
      obtain ⟨base,tail⟩ := List.forall_mem_cons.mp rows
      rw [groupRows]
      split
      · exact List.forall_mem_append.mpr ⟨base,ih tail⟩
      · exact ih tail

theorem digest (dims : List Dimensions) (height : ℕ) (rows : Plain rs) :
    Only Query (groupDigestM (Msg := Empty) (Chal := fun _ => PUnit)
      (D := Digest64) dims rs height) := by
  refine ⟨?_,fun _ => trivial⟩
  change Base (groupRows dims rs height).toArray
  rw [Base,List.toList_toArray]
  exact group dims height rows

theorem parent (i : ℕ) (d e : Digest64) :
    Only Query (parentM (Msg := Empty) (Chal := fun _ => PUnit)
      (T := Fp5Model) i d e) := by
  unfold parentM
  split <;> exact ⟨trivial,fun _ => trivial⟩

theorem inject (dims : List Dimensions) (height : ℕ) (rows : Plain rs) (d : Digest64) :
    Only Query (injectM (Msg := Empty) (Chal := fun _ => PUnit) dims rs height d) := by
  unfold injectM
  split
  · exact Only.bind (digest dims height rows) fun _ => ⟨trivial,fun _ => trivial⟩
  · trivial

theorem climb (dims : List Dimensions) (rows : Plain rs)
    (height i : ℕ) (d : Digest64) (path : List Digest64) :
    Only Query (climbM (Msg := Empty) (Chal := fun _ => PUnit) dims rs height i d path) := by
  induction path generalizing height i d with
  | nil => trivial
  | cons e path ih =>
    rw [climbM]
    exact Only.bind (parent i d e) fun node =>
      Only.bind (inject _ _ rows node) fun x => ih _ _ x

theorem openings {xs : Pile} (valid : Opened xs) (root : Digest64)
    (dims : Array Dimensions) (indices : Array ℕ) (paths : Array (List Digest64)) :
    Only Query (verifyOpeningsM (Msg := Empty) (Chal := fun _ => PUnit)
      root dims indices xs paths) := by
  unfold verifyOpeningsM
  split
  · apply allOnly
    intro u hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    unfold verifyQueryM
    split
    next index ys path _ read _ =>
      have plain : Plain ys.toList := valid ys (Array.mem_toList_iff.mpr (Array.mem_of_getElem? read))
      unfold verifyOpeningM
      split
      · exact Only.bind (digest _ _ plain) fun d =>
          Only.bind (climb _ plain _ _ d path) fun _ => trivial
      · trivial
    · trivial
  · trivial

theorem row_bytes {r : Row} (h : Base r) :
    V7.Merkle.rowBytes r = Cryptix.Merkle.Blake2b8Way.baseRowBytes (r.map V7.Merkle.project) := by
  have back : (r.map V7.Merkle.project).map V7.Merkle.base = r := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map,List.map_map]
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro x hx
    obtain ⟨a,rfl⟩ := h _ hx
    exact congrArg _ (V7.Merkle.project_base a)
  rw [← V7.Merkle.row_base,back]

theorem embedded (x : GoldilocksField) : Ground (Fp5Model.embed x) := by
  let u := V7Sample.model.symm (Fp5Model.embed x)
  have eq : Goldilocks.toZMod u.c0 = x :=
    congrArg Fp5Model.c0 (V7Sample.model.apply_symm_apply (Fp5Model.embed x))
  exact ⟨u.c0,congrArg Fp5Model.embed eq.symm⟩

theorem input (xs : Array (Array Goldilocks)) :
    Plain (xs.map (·.map starkModel.base.toModel)).toList := by
  intro r hr
  rw [Array.toList_map] at hr
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
  intro x hx
  rw [Array.toList_map] at hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨a,rfl⟩

theorem commit (r : Row) :
    Base (Compiled.encRow starkModel.leafEnc r) := by
  intro x hx
  rw [Compiled.encRow,Array.toList_flatMap] at hx
  obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp hx
  change x ∈ [Fp5Model.embed a.c0,Fp5Model.embed a.c1,Fp5Model.embed a.c2,
    Fp5Model.embed a.c3,Fp5Model.embed a.c4] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact embedded _

theorem opened_fn {n : ℕ} (f : Fin n → Array Row) (h : ∀ i, Plain (f i).toList) :
    Opened (Array.ofFn f) := by
  intro xs hxs
  rw [Array.toList_ofFn] at hxs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
  exact h i

theorem single {x : Row} (hx : Base x) : Plain #[x].toList := by
  intro r hr
  have e : r = x := by simpa using hr
  exact e.symm ▸ hx

end Rows

end Cryptix.CertiAkita.V7.Support
