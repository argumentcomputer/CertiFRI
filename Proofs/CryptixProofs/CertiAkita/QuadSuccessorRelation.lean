import CryptixProofs.CertiAkita.QuadSuccessorBinding

/-!
# The first fold as equations on one hidden successor

Only the actual issue, setup, lane oracle and carried digits are
inputs to the relation. No source table or precomputed partials are
inputs. The two paths can use arbitrary digits in the checked alphabets.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)
open LinkPath (Hash)
open QuadFold (Issue Run point lanes)
open QuadPartial (e T recover liftCarrier contract G)
open QuadTrace (convolution)

open QuadMatrixCommit (images slot native digits_recompose)
open QuadPartial (planeSlot beta planes)

variable {w : ℕ} {a : Profile}

def decode8 (r : Path w) (u : Fin w) (k : Fin 256) : K :=
  ∑ i : Fin 8, (65536 : K)^i.val * scalar (r.main (slot u i) k)

def decodeE (a : Profile) (r : Path (2*a.width)) : Partial a :=
  fun b k => ∑ t : Fin 2, beta t * algebraMap K L (decode8 r (planeSlot b t) k)

def decodeT (a : Profile) (r : Path (4*a.width)) : Fin a.width → Fin 1024 → K :=
  fun b k => decode8 r (native b ⟨k.val/256,by omega⟩) ⟨k.val%256,by omega⟩

def openingPath (s : Array F) (a : Profile) (u : Partial a) :=
  Path.canonical s (planes a u) (2*a.width)

def sourcePath (s cells : Array F) (a : Profile) :=
  Path.canonical s (images s cells a.width a.width) (4*a.width)

theorem decode8_canonical (s v : Array F) (j : Fin w) (k : Fin 256) :
    decode8 (Path.canonical s v w) j k = scalar (v.getD (j.val*256+k.val) 0) := by
  rw [decode8,Path.canonical,digits_recompose,Nat.zero_add]

theorem decodeE_opening (s : Array F) (a : Profile) (u : Partial a) :
    decodeE a (openingPath s a u) = u := by
  funext b k
  unfold decodeE openingPath
  conv => rhs; rw [← QuadPartial.coordinates (u b k)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [decode8_canonical]
  simp only [planeSlot,QuadPartial.planes_at]

theorem decodeT_source (s cells : Array F) (a : Profile) :
    decodeT a (sourcePath s cells a) = T s cells a := by
  funext b k
  rw [decodeT,sourcePath,decode8_canonical]
  have eq : (native b ⟨k.val/256,by omega⟩).val*256+
      (⟨k.val%256,by omega⟩ : Fin 256).val = b.val*1024+k.val := by
    dsimp [native]
    omega
  rw [eq,Array.getD_eq_getD_getElem?,QuadMatrixCommit.images_at,Option.getD_some,T]

structure Equations (s : Array F) (k : Key) (out : Issue) (H : Hash)
    (x : Witness k.profile) : Prop where
  source : x.source.Equations s k.row
  opening : x.opening.Equations s out.opening
  direct : recover k.profile (point out) (decodeE k.profile x.opening) =
    model out.checked.request.value
  image : QuadPartial.A s k.profile (decodeZ x.response) =
    fun j => ∑ i, convolution (QuadPartial.iota (lanes H out k.profile i))
      (decodeT k.profile x.source i) j
  folded : contract k.profile (point out) (G k.profile (decodeZ x.response)) =
    fun j => ∑ i, convolution (liftCarrier (lanes H out k.profile i))
      (decodeE k.profile x.opening i) j

def Accepts (s : Array F) (k : Key) (out : Issue) (H : Hash) (v : Array F) : Prop :=
  ∃ x, read? k.profile v = some x ∧ Equations s k out H x

def honest (s cells : Array F) (a : Profile) (out : Issue) (H : Hash) : Witness a :=
  { response := encodeZ (QuadFold.response H out a cells)
    opening := openingPath s a (e a cells (point out))
    source := sourcePath s cells a }

theorem honest_ranged (s cells : Array F) (a : Profile) (out : Issue) (H : Hash) :
    Ranged (honest s cells a out H) :=
  ⟨encodeZ_ranged _,Path.canonical_ranged ..,Path.canonical_ranged ..⟩

end Cryptix.CertiAkita.QuadSuccessor
