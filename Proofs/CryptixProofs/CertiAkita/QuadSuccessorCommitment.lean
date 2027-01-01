import CryptixProofs.CertiAkita.QuadSuccessorGrid
import CryptixProofs.CertiAkita.QuadSuccessorHonest

/-!
# Bounded disagreements at a successor commitment

A different accepted vector under the same 256-byte payload yields
a pair of unequal bounded inputs with equal action in a specific
matrix. This is deterministic binding up to the given conflict,
without any hardness estimate for the candidate dimensions.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Next

variable {a : Profile} {x y : Witness a} {s u v : Array F} {cm : Row}

def outer (s : Array F) (a : Profile) (v : Array F) :=
  Path.canonical s (images s a v) (4*256)

def Disagreement (s : Array F) (a : Profile) (u v : Array F) : Prop :=
  (∃ b, RowConflict (matrix s a) (block a u b) (block a v b) 65535) ∨
  Path.Conflict s (outer s a u) (outer s a v)

attribute [local irreducible] images Poly.action

theorem same_actions (eq : outer s a u = outer s a v) (b : Fin 256) :
    Poly.action (matrix s a) (block a u b) 0 =
      Poly.action (matrix s a) (block a v b) 0 := by
  have same : QuadMatrixCommit.digits (images s a u) 256 (4*256) 0 =
      QuadMatrixCommit.digits (images s a v) 256 (4*256) 0 := congrArg Path.main eq
  funext k
  rw [← images_at,← images_at]
  let j : Fin (4*256) := ⟨(b.val*1024+k.val)/256,by omega⟩
  let r : Fin 256 := ⟨k.val%256,by omega⟩
  have addr : (0+j.val)*256+r.val = b.val*1024+k.val := by dsimp [j,r];omega
  have value := QuadMatrixCommit.digits_value same j r
  rwa [addr] at value

theorem binding (hu : commit? s a u = some cm) (hv : commit? s a v = some cm) :
    u = v ∨ Disagreement s a u v := by
  obtain ⟨_,⟨x,ru⟩,pu⟩ := commit_iff.mp hu
  obtain ⟨_,⟨y,rv⟩,pv⟩ := commit_iff.mp hv
  have eu : (outer s a u).Equations s cm := by rw [← pu];exact Path.canonical_eqns ..
  have ev : (outer s a v).Equations s cm := by rw [← pv];exact Path.canonical_eqns ..
  rcases Path.binding (u:=outer s a u) (v:=outer s a v)
    (Path.canonical_ranged ..) (Path.canonical_ranged ..) eu ev with same|hit
  · by_cases eq : ∀ b, block a u b = block a v b
    · exact .inl (block_injective ru rv eq)
    · obtain ⟨b,ne⟩ := not_forall.mp eq
      exact .inr (.inl ⟨b,ne,same_actions same b,
        main_difference (block_ranged ru b) (block_ranged rv b)⟩)
  · exact .inr (.inr hit)

theorem binding_bytes {cm₁ cm₂ : Row} (hu : commit? s a u = some cm₁)
    (hv : commit? s a v = some cm₂) (same : QuadProduct.encodeRow cm₁ = QuadProduct.encodeRow cm₂) :
    u = v ∨ Disagreement s a u v := by
  cases QuadMatrixCommit.encodeRow_injective same
  exact binding hu hv

def Opens (s : Array F) (a : Profile) (v : Array F) (bytes : ByteArray) : Prop :=
  ∃ cm, commit? s a v = some cm ∧ QuadRoot.parse? bytes = some cm

theorem Opens.size {bytes : ByteArray} (h : Opens s a v bytes) : bytes.size = 256 := by
  obtain ⟨_,_,eq⟩ := h
  rw [(QuadRoot.parse_iff ..).mp eq,QuadProduct.encodeRow_size]

theorem Opens.binding {bytes : ByteArray} (hu : Opens s a u bytes) (hv : Opens s a v bytes) :
    u = v ∨ Disagreement s a u v := by
  obtain ⟨_,cu,eu⟩ := hu
  obtain ⟨_,cv,ev⟩ := hv
  exact binding_bytes cu cv (((QuadRoot.parse_iff ..).mp eu).symm.trans
    ((QuadRoot.parse_iff ..).mp ev))

theorem honest_commit (cells : Array F) (out : QuadFold.Issue) (H : LinkPath.Hash)
    (setup : QuadSetup.Receipt a.capacity s) :
    let w := pack (honest s cells a out H)
    commit? s a w = some (commit s a w) :=
  commit_iff.mpr ⟨setup.size,⟨_,(read_iff ..).mpr ⟨rfl,honest_ranged ..⟩⟩,rfl⟩

end Next
end Cryptix.CertiAkita.QuadSuccessor
