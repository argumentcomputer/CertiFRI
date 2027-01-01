import CryptixProofs.CertiAkita.LinkGameSeed
import CryptixProofs.CertiAkita.LinkGameBind
import CryptixProofs.CertiAkita.LinkGameRound

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


attribute [local irreducible] WideAir.hashParts LinkDigest.hash fullHash LinkDigest.read
  LinkWire.gold? LinkWire.draw? LinkWire.report? LinkWire.moment? LinkWire.unsigned? readScalar?
  LinkWire.stepHash LinkWire.seedHash LinkWire.bodyHash

private theorem same_bind {A B : Type} {x : Option A} {f g : A → Option B}
    (agree : ∀ a, x = some a → f a = g a) :
    (x >>= f) = (x >>= g) := by
  cases x with
  | none => rfl
  | some a => exact agree a rfl

private theorem fold_same {A : Type} (f g : A → ℕ → Option A) (xs : List ℕ) (s : A)
    (agree : ∀ i ∈ xs, ∀ a, f a i = g a i) :
    xs.foldlM f s = xs.foldlM g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldlM_cons,List.foldlM_cons,agree i List.mem_cons_self s]
    refine same_bind (x := g s i) ?_
    exact fun a _ => ih a fun j hj => agree j (List.mem_cons_of_mem i hj)

theorem rounds_concrete (wire : ByteArray) (t : Rounds) (nv : ℕ) (small : nv ≤ 32) :
    (List.range nv).foldlM (round? fullHash wire) t =
      (List.range nv).foldlM (LinkWire.round? wire) t :=
  fold_same (round? fullHash wire) (LinkWire.round? wire) (List.range nv) t
    (fun i hi a => round_concrete wire a i ((List.mem_range.mp hi).trans_le small))

end Cryptix.CertiAkita.LinkGame
