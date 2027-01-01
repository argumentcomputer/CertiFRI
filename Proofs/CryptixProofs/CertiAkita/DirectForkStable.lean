import CryptixProofs.CertiAkita.DirectForkObserved

/-!
# Stability of the observed images across a signed readout

The two F and H paths can vary off their common main columns.
If the main columns agree, all decoded image and carrier entries
agree. A path disagreement is kept as actual bounded evidence.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)

open Product.Fold (component_agrees imageSlice imageWithin assembleT_apply)
abbrev radius := Direct.Tail.Sign.R
open Direct.Tail.Rows (decoded_partial HConflict pathH_compare)

variable {a : Profile} {s u v : Array F}

theorem image_cell (same : (pathF a u).main = (pathF a v).main)
    (b : Index a) (j : Fin 1024) {i : ℕ}
    (lo : 1024+16*blocks a+4*32*b.val+32*(imageSlice j).val ≤ i)
    (hi : i < 1024+16*blocks a+4*32*b.val+32*(imageSlice j).val+32) :
    Product.cell u (i*256+(imageWithin j).val) = Product.cell v (i*256+(imageWithin j).val) := by
  have live : b.val < blocks a := b.isLt
  let t : Fin (8*(16*blocks a)) := ⟨i-(1024+16*blocks a),by omega⟩
  have read := congrFun (congrFun same t) (imageWithin j)
  let address := (1024+16*blocks a)*256+t.val*256+(imageWithin j).val
  change u.getD address 0 = v.getD address 0 at read
  have eq : address = i*256+(imageWithin j).val := by dsimp [address,t];omega
  rw [eq] at read
  rw [Product.cell,Product.cell,read]

theorem same_images (same : (pathF a u).main = (pathF a v).main) :
    images a u = images a v := by
  funext b j
  apply (algebraMap K L).injective
  rw [images,images,imageValue_eq,imageValue_eq,decodedT,decodedT,assembleT_apply,assembleT_apply]
  apply component_agrees
  exact fun _ lo hi => image_cell same b j lo hi

structure Stable (a : Profile) (u v : Array F) : Prop where
  image : (pathF a u).main = (pathF a v).main
  opening : (pathH a u).main = (pathH a v).main

theorem Stable.transfer {c : Claim} {z : Response a} (stable : Stable a u v)
    (ok : Validated a s c v z) : Validated a s c u z := by
  have partialEq : evals a u = evals a v :=
    funext (fun i => decoded_partial stable.opening i)
  rw [Validated,same_images stable.image,partialEq]
  exact ok

def Changed (a : Profile) (s u v : Array F) :=
  PathDisagreement s (pathF a u) (pathF a v) (radius a+radius a) (radius a+radius a) ∨
    HConflict a s u v (radius a) (radius a)

theorem compare_paths {cm op : Image} (size : s.size = a.capacity)
    (small : ∀ i, Direct.Tail.Sum.magnitude u i ≤ radius a)
    (small' : ∀ i, Direct.Tail.Sum.magnitude v i ≤ radius a)
    (l : (pathF a u).Equations s cm) (l' : (pathF a v).Equations s cm)
    (t : (pathH a u).Equations s op) (t' : (pathH a v).Equations s op) :
    Stable a u v ∨ Changed a s u v := by
  obtain ⟨first,_,bits⟩ := path_capacity a
  have f := path_compare (first.trans_eq size.symm) (bits.trans_eq size.symm)
    (loaded_bound a u (16*blocks a) (1024+16*blocks a) 0 65536 small)
    (loaded_bound a v (16*blocks a) (1024+16*blocks a) 0 65536 small') l l'
  rcases f with e|bad
  · rcases pathH_compare a s u v op size small small' t t' with p|bad
    · exact .inl ⟨congrArg QuadSuccessor.Path.main e,congrArg QuadSuccessor.Path.main p⟩
    · exact .inr (.inr bad)
  · exact .inr (.inl bad)

end Cryptix.CertiAkita.Direct.Fork.Tail
