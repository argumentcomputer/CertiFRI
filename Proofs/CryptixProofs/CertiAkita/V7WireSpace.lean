import CryptixProofs.CertiAkita.V7WireHash
import CryptixProofs.CertiAkita.V7IndexFields
import CryptixProofs.CertiAkita.V7Tagged

/-!
# A single finite domain of initialized BLAKE2b messages

The cap bounds the message length. Every 512-bit initial state and
every message up to that length is available for quantum queries.
The total extension outside the cap is explicit. The APQ2 family,
all bounded Merkle requests and all v7 squeeze addresses fit.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

abbrev Box (cap : ℕ) := {a : Label // a.2.size ≤ cap}

def code (cap : ℕ) (v : Box cap) :=
  (v.val.1,Index.string cap v.val.2)

theorem code_injective (cap : ℕ) : Function.Injective (code cap) := by
  intro a b h
  have first := congrArg Prod.fst h
  have second := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext first (Index.string_inj a.property b.property second))

scoped instance finite (cap : ℕ) : Fintype (Box cap) :=
  Fintype.ofInjective _ (code_injective cap)

variable {cap : ℕ} (outside : Table) (H : Box cap → Reply)

def extend (v : Label) : Reply := if h : v.2.size ≤ cap then H ⟨v,h⟩ else outside v

theorem extend_at (v : Box cap) : extend outside H v.val = H v := by
  rw [extend,dite_eq_left v.property]

theorem extend_concrete (cap : ℕ) :
    extend concrete (fun v : Box cap => concrete v.val) = concrete := by
  funext v
  unfold extend
  split <;> rfl

variable (sys : System5) (extra : ℕ)

def limit := max 18037 (max (Index.rowCap (Sponge.rows sys)) extra)

theorem enough : 18037 ≤ limit sys extra := le_max_left ..

theorem outer_size (x : Public.Domain) :
    (label (.inl x)).2.size ≤ limit sys extra :=
  (Family.serialize_size x).trans (enough sys extra)

theorem squeeze_size (r : UInt64) (s : Digest64) (i : UInt64) :
    (label (.inr (.inr (.squeeze r s i)))).2.size ≤ limit sys extra :=
  (Physical.squeeze_size ..).trans_le (le_trans (by decide) (enough sys extra))

theorem absorb_size (r : UInt64) (d : Digest64) (bytes : ByteArray) :
    (label (.inr (.inr (.absorb r d bytes)))).2.size ≤ limit sys extra ↔
      72 + bytes.size ≤ limit sys extra := by
  change (Physical.payload (.absorb r d bytes)).size ≤ _ ↔ _
  rw [Physical.absorb_size]

theorem tree_size (q : Merkle.Query)
    (ok : match q with | .rows xs => xs.size ≤ Sponge.rows sys | .node .. => True) :
    (label (.inr (.inl q))).2.size ≤ limit sys extra := by
  cases q with
  | rows xs => exact (Index.row_size xs ok).trans ((le_max_left ..).trans (le_max_right ..))
  | node a b =>
    change (a.toBytes ++ b.toBytes).size ≤ _
    rw [ByteArray.size_append,Digest64.toBytes_size,Digest64.toBytes_size]
    exact le_trans (by decide) (enough sys extra)

def outer : Public.Domain ↪ Box (limit sys extra) where
  toFun x := ⟨label (.inl x),outer_size sys extra x⟩
  inj' := fun _ _ eq => Sum.inl.inj (injective (congrArg Subtype.val eq))

theorem outside_independent (H : Box (limit sys extra) → Reply) :
    publicPart (extend outside H) = H ∘ outer sys extra :=
  funext fun x => extend_at outside H (outer sys extra x)

end Cryptix.CertiAkita.V7.WireHash
