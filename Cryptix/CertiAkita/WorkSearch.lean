import Cryptix.CertiAkita.HashPrefix
import Cryptix.CertiAkita.OuterKey

/-!
# Reuse the fixed hash prefix in GKR and AIR work searches

A four-byte nonce always leaves at least one byte after the complete
prefix blocks. In sum-check keys the already sampled points follow it.
Only the prover uses precomputation. Each accelerated search has the
same first successful nonce, digest and scalar as direct hashing.
-/

namespace Cryptix.CertiAkita.WorkSearch

open Fp128 OuterGkr Cryptix.CertiBlake2b

abbrev Result := Option (V2.Nonce × Digest64 × Ext)

def search (tries : Nat) (hash : V2.Nonce → Digest64) : Result := Id.run do
  if tries > 2^32 then return none
  for i in [0:tries] do
    let nonce : V2.Nonce := ⟨le 4 i, le_size 4 i⟩
    let digest := hash nonce
    if let some r := OuterRound.draw? digest then return some (nonce,digest,r)
  return none

theorem search_sound {tries : Nat} {hash : V2.Nonce → Digest64} {nonce : V2.Nonce}
    {digest : Digest64} {r : Ext} (h : search tries hash = some (nonce,digest,r)) :
    digest = hash nonce ∧ OuterRound.draw? digest = some r := by
  unfold search at h
  split at h
  · cases h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize List.range' _ _ _ = ns at h
  induction ns with
  | nil => simp at h
  | cons i rest ih =>
    rw [List.forIn_cons] at h
    dsimp only [bind, pure, Id.run] at h
    cases hd : OuterRound.draw? (hash ⟨le 4 i, le_size 4 i⟩) with
    | none => rw [hd] at h; exact ih h
    | some x => rw [hd] at h; cases h; exact ⟨rfl,hd⟩

def cached (tries : Nat) (personal pre post : ByteArray) : Result :=
  let p := HashPrefix.prepare personal pre
  search tries fun n => HashPrefix.resume p (n.val ++ post)

theorem cached_eq (tries : Nat) (personal pre post : ByteArray)
    (hash : V2.Nonce → Digest64)
    (framed : ∀ n, hash n = hashWithPersonal personal (pre ++ (n.val ++ post))) :
    cached tries personal pre post = search tries hash := by
  unfold cached
  refine congrArg (search tries) (funext fun n => ?_)
  have live : 0 < (n.val ++ post).size := by rw [ByteArray.size_append,n.property]; omega
  exact (HashPrefix.resume_eq personal pre (n.val ++ post) live).trans (framed n).symm

/-- Part of the nested sum-check request before its nonce. -/
def sc (n : Nat) (stage : OuterRound.Stage) (anchor : Digest64)
    (prev : OuterRound.Result) (body : ByteArray) :=
  le 1 n ++ anchor.toBytes ++ V2.octet stage.tag ++ prev.link.toBytes ++ prev.value.encode ++ body

end Cryptix.CertiAkita.WorkSearch
