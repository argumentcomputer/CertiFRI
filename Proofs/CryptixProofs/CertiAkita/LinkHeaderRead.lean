import CryptixProofs.CertiAkita.LinkHeaderData

/-!
# Report reads are local to the binding bytes

All 704 unsigned offset words and all 635 signed moments lie within
the half-open interval [4, roundsStart). The first four bytes and any
following quadratic round bodies do not affect the result.
-/

namespace Cryptix.CertiAkita.LinkHeader

open LinkDigest (Seed Bind)
open LinkWire (componentCount momentCount reportCount roundsStart)

def Agrees (x y : ByteArray) : Prop :=
  ∀ i, 4 ≤ i → i < roundsStart → x[i]? = y[i]?

theorem header_agrees (s : Seed) (b : Bind) (wire : ByteArray)
    (bound : b.reports = wire.extract 4 roundsStart) : Agrees (header s b) wire := by
  intro i lo hi
  have live : i < (header s b).size := by rw [header_size]; exact hi
  have length := b.size
  rw [bound,ByteArray.size_extract] at length
  have stop : roundsStart = 17908 := rfl
  have inside : i < wire.size := by omega
  have start : (Fp128.le 4 s.nonce.val).size ≤ i := by rw [Fp128.le_size]; exact lo
  rw [header,bound] at live ⊢
  rw [getElem?_pos (Fp128.le 4 s.nonce.val ++ wire.extract 4 roundsStart) i live,
    getElem?_pos wire i inside,ByteArray.getElem_append_right start,ByteArray.getElem_extract]
  simp only [Fp128.le_size,Nat.add_sub_of_le lo]

private theorem fold_same (is : List ℕ) (f g : ℕ → ℕ → Option ℕ)
    (same : ∀ i ∈ is, ∀ n, f n i = g n i) (n : ℕ) :
    is.foldlM f n = is.foldlM g n := by
  induction is generalizing n with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp same
    rw [List.foldlM_cons,List.foldlM_cons,first]
    exact congrArg (fun k => (g n i).bind k) (funext (ih rest))

private theorem map_same {A : Type} (is : List ℕ) (f g : ℕ → Option A)
    (same : ∀ i ∈ is, f i = g i) : is.mapM f = is.mapM g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp same
    rw [List.mapM_cons,List.mapM_cons,first,ih rest]

variable {x y : ByteArray}

theorem Agrees.unsigned (same : Agrees x y) (start width : ℕ)
    (lo : 4 ≤ start) (hi : start+width ≤ roundsStart) :
    LinkWire.unsigned? x start width = LinkWire.unsigned? y start width := by
  unfold LinkWire.unsigned?
  apply fold_same
  intro i hit n
  have small := List.mem_range.mp hit
  rw [same (start+i) (by omega) (by omega)]

attribute [local irreducible] LinkWire.unsigned?

theorem Agrees.report (same : Agrees x y) {i : ℕ} (live : i < reportCount) :
    LinkWire.report? x i = LinkWire.report? y i := by
  have stop : roundsStart = 17908 := rfl
  change i < 704 at live
  rw [LinkWire.report?,LinkWire.report?,same.unsigned (4+11*i) 11 (by omega) (by omega)]

theorem Agrees.moment (same : Agrees x y) {i : ℕ} (live : i < componentCount*momentCount) :
    LinkWire.moment? x i = LinkWire.moment? y i := by
  have stop : roundsStart = 17908 := rfl
  have beginMoments : LinkWire.momentsStart = 7748 := rfl
  change i < 635 at live
  rw [LinkWire.moment?,LinkWire.moment?,
    same.unsigned (LinkWire.momentsStart+16*i) 16 (by omega) (by omega)]

theorem Agrees.reports (same : Agrees x y) :
    (List.range reportCount).mapM (LinkWire.report? x) =
      (List.range reportCount).mapM (LinkWire.report? y) :=
  map_same _ _ _ (fun _ h => same.report (List.mem_range.mp h))

theorem Agrees.moments (same : Agrees x y) :
    (List.range (componentCount*momentCount)).mapM (LinkWire.moment? x) =
      (List.range (componentCount*momentCount)).mapM (LinkWire.moment? y) :=
  map_same _ _ _ (fun _ h => same.moment (List.mem_range.mp h))

end Cryptix.CertiAkita.LinkHeader
