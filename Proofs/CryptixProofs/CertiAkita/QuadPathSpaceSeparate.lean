import CryptixProofs.CertiAkita.QuadPathSpaceLabel

/-!
# Separation of the quadratic transcript inputs

Tag codes suffice except between post draws and round draws.
For that pair the coordinate is part of the length-framed message.
The disjointness statements refer only to oracle addresses.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open LinkCoin (tagCode goldPlace signPlace)

private theorem separate_marker {z : Space}
    (code : tagCode z = 253 ∨ tagCode z = 271 ∨ tagCode z = 270) :
    z ∉ Set.range place ∧ z ∉ Set.range postPlace := by
  have different (a : Key) : parent a ≠ z := by
    intro same
    rw [← same,parent_code] at code
    cases a <;> simp only [marker] at code <;> omega
  have distinct (d : Digest64) (i : ℕ) : drawPlace d i ≠ z := by
    intro same
    rw [← same,draw_code] at code
    omega
  constructor
  · rintro ⟨a|⟨⟨⟨⟩,d⟩,i⟩,hit⟩
    · exact different a hit
    · exact distinct d 3 hit
  · rintro ⟨a|⟨⟨⟨⟩,d⟩,i⟩,hit⟩
    · exact different a hit
    · exact distinct d i.val hit

theorem post_ne_draw (d : Digest64) (i : Fin 3) (e : Digest64) :
    drawPlace d i.val ≠ drawPlace e 3 := by
  intro h
  have bad := (draw_injective (d := d) (e := e) (i := ⟨i.val,by omega⟩)
    (j := ⟨3,by decide⟩) h).2
  have idx := congrArg Fin.val bad
  change i.val = 3 at idx
  omega

theorem off_post (d : Digest64) (i : Fin 3) : drawPlace d i.val ∉ Set.range place := by
  rintro ⟨a|⟨⟨⟨⟩,e⟩,_⟩,hit⟩
  · exact draw_ne_parent d i.val a hit.symm
  · exact post_ne_draw d i e hit.symm

theorem draw_off_post (d : Digest64) : drawPlace d 3 ∉ Set.range postPlace := by
  rintro ⟨a|⟨⟨⟨⟩,e⟩,i⟩,hit⟩
  · exact draw_ne_parent d 3 a hit.symm
  · exact post_ne_draw e i d hit

theorem off_gold (d : Digest64) (i : Fin 80) : goldPlace d i ∉ Set.range place :=
  (separate_marker (.inl (LinkCoin.gold_code d i))).1

theorem off_sign (d : Digest64) (i : Fin 262144) : signPlace d i ∉ Set.range place :=
  (separate_marker (.inr (.inl (LinkCoin.sign_code d i)))).1

theorem off_session (r d : P3.Digest64) : sessionPlace r d ∉ Set.range place :=
  (separate_marker (.inr (.inr (session_code r d)))).1

theorem gold_off_post (d : Digest64) (i : Fin 80) : goldPlace d i ∉ Set.range postPlace :=
  (separate_marker (.inl (LinkCoin.gold_code d i))).2

theorem sign_off_post (d : Digest64) (i : Fin 262144) : signPlace d i ∉ Set.range postPlace :=
  (separate_marker (.inr (.inl (LinkCoin.sign_code d i)))).2

theorem session_off_post (r d : P3.Digest64) : sessionPlace r d ∉ Set.range postPlace :=
  (separate_marker (.inr (.inr (session_code r d)))).2

theorem session_injective {r d r' d' : P3.Digest64} (h : sessionPlace r d = sessionPlace r' d') :
    r = r' ∧ d = d' := by
  have msg := congrArg Space.message h
  change put (put .empty r.toBytes) d.toBytes = put (put .empty r'.toBytes) d'.toBytes at msg
  obtain ⟨prefixBytes,state⟩ := put_inj msg (.inr (by simp only [P3.Digest64.toBytes_size]))
  obtain ⟨_,root⟩ := put_inj prefixBytes (.inl rfl)
  exact ⟨P3.digest64_toBytes_injective root,P3.digest64_toBytes_injective state⟩

end Cryptix.CertiAkita.QuadPath
