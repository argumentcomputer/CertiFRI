import CryptixProofs.CertiAkita.V7IndexFields
import CryptixProofs.CertiAkita.V7Checked

/-!
# Explicit logical v7 address for the tagged meter

The lane number comes first. Two further bits distinguish absorb,
squeeze, leaf row, and internal node. Their payloads share the same
register, with unused suffix bits zero. Challenge payloads carry a step,
state digest, length and the full typed observation list. Merkle payloads
use the existing v7 row and digest-pair encoding.

This register names all bounded sponge queries. It does not assert
that the concrete buffered challenger sends these bits to BLAKE2b.
-/

namespace Cryptix.CertiAkita.V7.Index

open Meter (Word)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.Exec.Stark (SpongeStarkMsg)

abbrev Msg := SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64
abbrev Query := Oracle.SpongeQuery Msg Digest64 Merkle.Query
abbrev Key (steps chunks rows : ℕ) :=
  Cryptix.CertiFRI.Qrom.BoundedSpongeQuery Goldilocks GoldilocksExt5 Digest64 Fp5Model
    steps chunks rows

def squeeze : Msg → Bool
  | .absorb _ => false
  | .squeeze _ => true

private theorem msg_inj {a b : Msg}
    (kind : squeeze a = squeeze b) (body : a.chunk = b.chunk) : a = b := by
  cases a <;> cases b <;> simp_all [squeeze,SpongeStarkMsg.chunk]

def challengeWidth (steps chunks : ℕ) :=
  Nat.clog 2 steps + (512 + chunkWidth chunks)

def challenge (steps chunks i : ℕ) (d : Digest64) (xs : List Obs) :
    Word (challengeWidth steps chunks) :=
  Fin.append (number steps i) (Fin.append (digest d) (chunk chunks xs))

private theorem challenge_inj {s c i j : ℕ} {a b : Digest64} {xs ys : List Obs}
    (left : i < s ∧ xs.length ≤ c) (right : j < s ∧ ys.length ≤ c)
    (eq : challenge s c i a xs = challenge s c j b ys) :
    i = j ∧ a = b ∧ xs = ys := by
  obtain ⟨pos,rest⟩ := separate eq
  obtain ⟨state,body⟩ := separate rest
  exact ⟨number_inj left.1 right.1 pos,digest_inj state,chunk_inj left.2 right.2 body⟩

def payloadWidth (s c r : ℕ) := max (challengeWidth s c) (max (rowWidth r) 1024)

def record (s c r : ℕ) : Query → Word (payloadWidth s c r + 2)
  | .chal i d m => tag false (squeeze m)
      (pad (payloadWidth s c r) (challenge s c i d m.chunk))
  | .other (.rows xs) => tag true false (pad (payloadWidth s c r) (row r xs))
  | .other (.node l h) => tag true true (pad (payloadWidth s c r) (node l h))

theorem record_inj (s c r : ℕ) :
    Function.Injective (fun x : Key s c r => record s c r x.val) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ same
  apply Subtype.ext
  change x = y
  change record s c r x = record s c r y at same
  rcases x with ⟨i,d,m⟩ | (xs|⟨l,h⟩) <;>
    rcases y with ⟨i',d',m'⟩ | (ys|⟨l',h'⟩) <;>
    simp only [record] at same <;>
    obtain ⟨kind,part,data⟩ := tag_inj same <;> try contradiction
  · have fit : challengeWidth s c ≤ payloadWidth s c r := le_max_left _ _
    obtain ⟨a,b,w⟩ := challenge_inj (s := s) (c := c) (xs := m.chunk) (ys := m'.chunk)
      hx hy (pad_inj fit data)
    rw [a,b,msg_inj part w]
  · have fit : rowWidth r ≤ payloadWidth s c r := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [row_inj (rows := r) (xs := xs) (ys := ys) hx hy (pad_inj fit data)]
  · have fit : 1024 ≤ payloadWidth s c r := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨rfl,rfl⟩ := node_inj (pad_inj fit data)
    rfl

def register (lanes steps chunks rows : ℕ) :=
  Nat.clog 2 lanes + (payloadWidth steps chunks rows + 2)

def address {l s c r : ℕ} (x : Key s c r × Fin l) : Word (register l s c r) :=
  Fin.append (number l x.2.val) (record s c r x.1.val)

theorem address_inj {l s c r : ℕ} :
    Function.Injective (address (l := l) (s := s) (c := c) (r := r)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  obtain ⟨lane,key⟩ := separate h
  exact Prod.ext (record_inj s c r key) (Fin.ext (number_inj i.isLt j.isLt lane))

variable (sys : System5) (b : BatchBounds)

def width :=
  register (Pool.length sys.fri) (Sponge.steps b) (Sponge.chunks sys b) (Sponge.rows sys)

def encode : Checked.Index sys b → Word (width sys b) :=
  address (l := Pool.length sys.fri) (s := Sponge.steps b) (c := Sponge.chunks sys b)
    (r := Sponge.rows sys)

theorem injective : Function.Injective (encode sys b) :=
  address_inj (l := Pool.length sys.fri) (s := Sponge.steps b) (c := Sponge.chunks sys b)
    (r := Sponge.rows sys)

def embedding : Checked.Index sys b ↪ Word (width sys b) := ⟨encode sys b,injective sys b⟩

end Cryptix.CertiAkita.V7.Index
