import CryptixProofs.CertiAkita.V7Support
import CryptixProofs.CertiAkita.V7SupportCell
import CryptixProofs.CertiAkita.V7IndexWidth

/-!
# Address encoding on the supported v7 scalar domain

Replace only the shape of a challenge payload. One shared digest
replaces the digest space in each observation. Merkle and lane fields
are unchanged. Injectivity depends on the single-digest invariant.
-/

namespace Cryptix.CertiAkita.V7.Support

open Meter (Word)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Exec.Stark (SpongeStarkMsg maxWidthBound)
open Cryptix.CertiFRI.Stark (BatchBounds)
open Index (Obs Query number digest tag pad separate pad_inj row row_inj node node_inj)

private theorem kind_eq {a b : Index.Msg}
    (kind : Index.squeeze a = Index.squeeze b) (body : a.chunk = b.chunk) : a = b := by
  cases a <;> cases b <;> simp_all [Index.squeeze,SpongeStarkMsg.chunk]

def challengeWidth (steps chunks : ℕ) := Nat.clog 2 steps + (512 + dataWidth chunks)

def challenge (steps chunks i : ℕ) (d : Digest64) (xs : List Obs) :
    Word (challengeWidth steps chunks) :=
  Fin.append (number steps i) (Fin.append (digest d) (data chunks xs))

private theorem challenge_inj {s c i j : ℕ} {a b : Digest64} {xs ys : List Obs}
    (left : i < s ∧ xs.length ≤ c) (right : j < s ∧ ys.length ≤ c)
    (lsx : (digestsIn xs).length ≤ 1) (lsy : (digestsIn ys).length ≤ 1)
    (eq : challenge s c i a xs = challenge s c j b ys) :
    i = j ∧ a = b ∧ xs = ys := by
  obtain ⟨pos,rest⟩ := separate eq
  obtain ⟨state,body⟩ := separate rest
  exact ⟨Index.number_inj left.1 right.1 pos,Index.digest_inj state,
    data_inj left.2 right.2 lsx lsy body⟩

def payloadWidth (s c r : ℕ) := max (challengeWidth s c) (max (Index.rowWidth r) 1024)

def record (s c r : ℕ) : Query → Word (payloadWidth s c r + 2)
  | .chal i d m => tag false (Index.squeeze m)
      (pad (payloadWidth s c r) (challenge s c i d m.chunk))
  | .other (.rows xs) => tag true false (pad (payloadWidth s c r) (row r xs))
  | .other (.node l h) => tag true true (pad (payloadWidth s c r) (node l h))

theorem record_inj {s c r : ℕ} {x y : Index.Key s c r}
    (short_x : Short x.val) (short_y : Short y.val)
    (eq : record s c r x.val = record s c r y.val) : x = y := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  apply Subtype.ext
  change x = y
  change record s c r x = record s c r y at eq
  rcases x with ⟨i,d,m⟩ | (xs|⟨l,h⟩) <;>
    rcases y with ⟨i',d',m'⟩ | (ys|⟨l',h'⟩) <;>
    simp only [record] at eq <;>
    obtain ⟨kind,part,payload⟩ := Index.tag_inj eq <;> try contradiction
  · have fit : challengeWidth s c ≤ payloadWidth s c r := le_max_left _ _
    obtain ⟨a,b,w⟩ := challenge_inj (s := s) (c := c) (xs := m.chunk) (ys := m'.chunk)
      hx hy short_x short_y (pad_inj fit payload)
    rw [a,b,kind_eq part w]
  · have fit : Index.rowWidth r ≤ payloadWidth s c r :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    rw [row_inj (rows := r) (xs := xs) (ys := ys) hx hy (pad_inj fit payload)]
  · have fit : 1024 ≤ payloadWidth s c r := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨rfl,rfl⟩ := node_inj (pad_inj fit payload)
    rfl

def register (lanes steps chunks rows : ℕ) :=
  Nat.clog 2 lanes + (payloadWidth steps chunks rows + 2)

variable (sys : System5) (b : BatchBounds)

def width :=
  register (Pool.length sys.fri) (V7.Sponge.steps b) (V7.Sponge.chunks sys b)
    (V7.Sponge.rows sys)

def encode (x : Small sys b) : Word (width sys b) :=
  Fin.append (number (Pool.length sys.fri) x.val.2.val)
    (record (V7.Sponge.steps b) (V7.Sponge.chunks sys b) (V7.Sponge.rows sys) x.val.1.val)

theorem injective : Function.Injective (encode sys b) := by
  intro x y eq
  obtain ⟨lane,key⟩ := separate eq
  apply Subtype.ext
  exact Prod.ext (record_inj (x := x.val.1) (y := y.val.1) x.property y.property key)
    (Fin.ext (Index.number_inj x.val.2.isLt y.val.2.isLt lane))

def embedding : Small sys b ↪ Word (width sys b) := ⟨encode sys b,injective sys b⟩

theorem dynamic_width (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (nq : sys.fri.numQueries = 187) (arity : sys.fri.maxLogArity ≤ 4)
    (lfp : sys.fri.logFinalPolyLen = 8) :
    width sys Index.dynamicBounds = 276156904 := by
  rw [width,Index.lanes,Index.steps,nq,Index.dynamic_chunks sys nc nw lfp,
    Index.dynamic_rows sys nc nw arity]
  change register 1305 76 862987 78368 = 276156904
  decide +kernel

end Cryptix.CertiAkita.V7.Support
