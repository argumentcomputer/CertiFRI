import CryptixProofs.CertiAkita.V7SupportRows

/-! Base-subfield support through path restoration, including sorting and deduplication. -/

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

abbrev Tree := Pruned.Node Fp5Model Digest64
def Clean (node : Tree) := Plain node.rows
def All (ns : List Tree) := ∀ n ∈ ns, Clean n
def Next : Option (List Tree × List Digest64) → Prop
  | none => True
  | some (ns,_) => All ns

private theorem erased {α : Type} {l : List α} (r : α → α → Bool) (p : α → Prop)
    (h : ∀ a ∈ l, p a) : ∀ a ∈ l.eraseRepsBy r, p a := by
  have loop (xs : List α) (a : α) (acc : List α)
      (head : p a) (tail : ∀ x ∈ xs, p x) (prev : ∀ x ∈ acc, p x) :
      ∀ x ∈ List.eraseRepsBy.loop r a xs acc, p x := by
    induction xs generalizing a acc with
    | nil =>
      simp only [List.eraseRepsBy.loop,List.mem_reverse]
      exact List.forall_mem_cons.mpr ⟨head,prev⟩
    | cons b bs ih =>
      obtain ⟨hb,hs⟩ := List.forall_mem_cons.mp tail
      rw [List.eraseRepsBy.loop]
      split
      · exact ih a acc head hs prev
      · exact ih b (a::acc) hb hs (List.forall_mem_cons.mpr ⟨head,prev⟩)
  cases l with
  | nil => exact h
  | cons a xs =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    exact loop xs a [] head tail (by simp)

theorem leaves (dims : List Dimensions) (height : ℕ)
    (qs : List (ℕ × List Row)) (plain : ∀ x ∈ qs, Plain x.2) :
    Keeps All (leavesM (Msg := Empty) (Chal := fun _ => PUnit) dims height qs) := by
  unfold leavesM
  dsimp only
  apply mapped (p := Clean)
  intro pair mem
  have rows := erased _ (fun x : ℕ × List Row => Plain x.2)
    (fun x h => plain x ((List.mergeSort_perm qs _).subset h)) pair mem
  apply Keeps.bind (constant (digest dims height rows) True trivial)
  intro d _
  exact rows

theorem node (dims : List Dimensions) (height : ℕ) {n : Tree} (hn : Clean n)
    (d : Digest64) (below : List (ℕ × List Digest64)) :
    Keeps Clean (nodeParentM (Msg := Empty) (Chal := fun _ => PUnit) dims height n d below) := by
  unfold nodeParentM
  apply Keeps.bind (constant (parent n.index n.digest d) True trivial)
  intro p _
  apply Keeps.bind (constant (inject dims height hn p) True trivial)
  exact fun _ _ => hn

theorem ascend (dims : List Dimensions) (height : ℕ) :
    ∀ (ns : List Tree) (ds : List Digest64), All ns →
      Keeps Next (ascendM (Msg := Empty) (Chal := fun _ => PUnit) dims height ns ds)
  | [],_,_ => by change All [];simp [All]
  | [_],[],_ => trivial
  | [n],d::ds,good => by
    rw [ascendM]
    apply Keeps.bind (node dims height (good _ List.mem_cons_self) d [])
    intro p hp
    change All [p]
    simpa [All] using hp
  | n::m::ns,ds,good => by
    obtain ⟨hn,rest⟩ := List.forall_mem_cons.mp good
    rw [ascendM.eq_def]
    dsimp only
    split
    · apply Keeps.bind (ascend dims height ns ds (List.forall_mem_cons.mp rest).2)
      rintro (_|⟨ps,more⟩) clean
      · trivial
      · apply Keeps.bind (node dims height hn m.digest _)
        intro p hp
        exact List.forall_mem_cons.mpr ⟨hp,clean⟩
    · cases ds with
      | nil => trivial
      | cons d ds =>
        apply Keeps.bind (ascend dims height (m::ns) ds rest)
        rintro (_|⟨ps,more⟩) clean
        · trivial
        · apply Keeps.bind (node dims height hn d _)
          intro p hp
          exact List.forall_mem_cons.mpr ⟨hp,clean⟩

theorem walk (dims : List Dimensions) :
    ∀ (height : ℕ) (ns : List Tree) (ds : List Digest64), All ns →
      Only Query (walkM (Msg := Empty) (Chal := fun _ => PUnit) dims height ns ds)
  | 0,_,_,_ => trivial
  | h+1,ns,ds,good => by
    rw [walkM.eq_def]
    apply Keeps.thenOnly (ascend dims h ns ds good)
    rintro (_|⟨ps,more⟩) clean
    · trivial
    · dsimp only
      split
      · exact walk dims h ps more clean
      · trivial

theorem restore {xs : Pile} (valid : Opened xs) (dims : Array Dimensions)
    (indices : Array ℕ) (pruned : PrunedPaths Digest64) :
    Only Query (restorePathsM (Msg := Empty) (Chal := fun _ => PUnit) dims indices xs pruned) := by
  unfold restorePathsM
  split
  · trivial
  · dsimp only
    apply Keeps.thenOnly (leaves _ _ _ ?_)
    · intro ns good
      split
      · apply Only.bind (walk _ _ ns _ good)
        intro res
        split <;> trivial
      · trivial
    · intro q h
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.of_mem_zip h).2
      rw [←eq]
      exact valid r hr

end Rows

end Cryptix.CertiAkita.V7.Support
