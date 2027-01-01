import CryptixProofs.CertiAkita.BookTerminalFold
import CryptixProofs.CertiAkita.BookMatrix

/-!
# Semantic receipt of the direct terminal check

The five equations reference the complete six-block arrays. The two
digests bind only the recovered sixth blocks, and the trace uses all
six evaluation rings. This check takes the challenges as inputs. The
wire reader supplies the Rice bound and replay supplies the tape.
-/

namespace Cryptix.CertiAkita.BookTerminal

open BookSparse (Challenge)
open BookRing (poly)
open Fp128 (F)

structure Receipt (v : Book.Terminal) (cs : Array Challenge) (last : Last) : Prop where
  point : v.input.point.size = 17
  sentE : v.data.e.size = 320
  sentT : v.data.t.size = 1280
  zSize : v.data.z.size = 16384
  signed : ∀ x ∈ v.data.z, -32768 ≤ x ∧ x ≤ 32767
  count : cs.size = 6
  rows : ∀ c ∈ cs, c.row.size = 64
  eSize : last.e.size = 64
  tSize : last.t.size = 256
  inverse : last.inverse.size = 64 ∧
    Poly.mul (poly 64 (challenge cs 5)) (poly 64 last.inverse) = Poly.one
  image : BookMatrix.mul? v.data.z = some last.matrix
  evaluation : folded cs (v.data.e ++ last.e) 1 0 = poly 64 (position v.input.point v.data.z)
  matrix : ∀ i : Fin 4, folded cs (v.data.t ++ last.t) 4 i.val = poly 64 (ring last.matrix i.val)
  eDigest : digest last.e = v.data.eDigest
  tDigest : digest last.t = v.data.tDigest
  opening : trace v.input.point (v.data.e ++ last.e) = v.input.value

variable {v : Book.Terminal} {cs : Array Challenge} {last : Last}

attribute [local irreducible] BookRing.recover? BookRing.inverse? partialSum
  BookMatrix.mul? solveRows? position digest trace

theorem checked_receipt (h : checked? v cs = some last) : Receipt v cs last := by
  obtain ⟨read,ed,td,opening⟩ := (checked_iff ..).mp h
  obtain ⟨_,guarded,read⟩ := Option.bind_eq_some_iff.mp read
  have sh : shape v cs = true := by
    by_cases ok : shape v cs = true
    · exact ok
    · simp [guard,ok] at guarded
  simp only [shape,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true_iff_forall_mem,and_assoc] at sh
  obtain ⟨point,sentE,sentT,size,count,rows⟩ := sh
  obtain ⟨c,pick,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨inv,inverse,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨e,recover,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨az,image,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨t,solved,done⟩ := Option.bind_eq_some_iff.mp read
  obtain rfl := Option.some.inj done
  obtain ⟨_,signed,_⟩ := (BookMatrix.mul?_iff ..).mp image
  obtain ⟨len,solves⟩ := solveRows_spec solved
  have eLen := (BookRing.recover_spec recover).1
  have lastChallenge : challenge cs 5 = c.row := by simp [challenge,pick]
  refine ⟨point,sentE,sentT,size,signed,count,rows,eLen,len,?_,image,?_,?_,ed,td,opening⟩
  · rw [lastChallenge]
    exact poly_inverse inverse
  · apply complete sentE (by decide : 0 < 1) pick recover
    exact Array.extract_eq_self_of_le (Nat.le_of_eq eLen)
  · intro i
    exact complete sentT i.isLt pick (solves i) rfl

theorem Receipt.action (h : Receipt v cs last) :
    ∃ s, Fp128.setup? Fp128.seed = some s ∧
      BookMatrix.IsProduct s ⟨v.data.z,h.zSize⟩ last.matrix ∧
      ∀ i : Fin 4, folded cs (v.data.t ++ last.t) 4 i.val =
        Poly.action (BookMatrix.matrix s) (BookMatrix.columns ⟨v.data.z,h.zSize⟩) i := by
  obtain ⟨_,_,s,setup,product⟩ := (BookMatrix.mul?_iff ..).mp h.image
  refine ⟨s,setup,product,?_⟩
  intro i
  rw [h.matrix,ring,product.row i,poly_ofFn]

/-- The challenge and the two completed ring slices used at every live
block are present and full-width. No default value participates. -/
theorem Receipt.live (h : Receipt v cs last) (i : Fin 6) (row : Fin 4) :
    (∃ c, cs[i.val]? = some c ∧ challenge cs i.val = c.row ∧ c.row.size = 64) ∧
    (ring (v.data.e ++ last.e) i.val).size = 64 ∧
    (ring (v.data.t ++ last.t) (i.val*4+row.val)).size = 64 := by
  have bound : i.val < cs.size := by rw [h.count]; exact i.isLt
  have pick := Array.getElem?_eq_getElem bound
  refine ⟨⟨_,pick,by simp [challenge,pick],h.rows _ (Array.mem_of_getElem? pick)⟩,?_,?_⟩
  · apply ring_size
    rw [Array.size_append,h.sentE,h.eSize]
    omega
  · apply ring_size
    rw [Array.size_append,h.sentT,h.tSize]
    omega

end Cryptix.CertiAkita.BookTerminal
