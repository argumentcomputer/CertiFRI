import CryptixProofs.CertiAkita.LinkDigestHead
import CryptixProofs.CertiAkita.LinkDigestFrame

/-!
# Injective query labels for the complete linked chain

The only variable-width seed part is the AIR section. Its left prefix
has a fixed size and its trailing nonce has exactly four bytes. Each
domain has a different eleventh offset byte in its personalization.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkDigest

open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)

def fullLabel (a : FullAddr) := ((fullTag a).toUTF8,payload (fullParts a))

theorem fullHash_label (a : FullAddr) : fullHash a = concrete (fullLabel a) :=
  (concrete_eq (fullTag a) (fullParts a)).symm

theorem start_inj {x y : Seed}
    (h : payload (fullParts (.inl (.start x))) = payload (fullParts (.inl (.start y)))) :
    x = y := by
  rcases x with ⟨c,d,a,i,hc,_⟩
  rcases y with ⟨c',d',a',i',hc',_⟩
  change put (put (put (put .empty c) d.toBytes) a) (le 4 i.val) =
    put (put (put (put .empty c') d'.toBytes) a') (le 4 i'.val) at h
  obtain ⟨pre,nonce⟩ := put_inj h (.inr (by simp only [le_size]))
  obtain ⟨first,air⟩ := put_inj pre (.inl (by
    simp only [put_size,hc,hc',Digest64.toBytes_size]))
  obtain ⟨head,words⟩ := put_inj first (.inr (by simp only [Digest64.toBytes_size]))
  obtain ⟨_,context⟩ := put_inj head (.inl rfl)
  have root := Digest64.toBytes_injective words
  have idx := index_inj (n := 16) (by decide) nonce
  subst c' d' a' i'
  rfl

theorem bind_inj {x y : Bind}
    (h : payload (fullParts (.inl (.bind x))) = payload (fullParts (.inl (.bind y)))) :
    x = y := by
  rcases x with ⟨d,r,hr⟩
  rcases y with ⟨d',r',hr'⟩
  change put (put .empty d.toBytes) r = put (put .empty d'.toBytes) r' at h
  obtain ⟨pre,reports⟩ := put_inj h (.inr (hr.trans hr'.symm))
  obtain ⟨_,words⟩ := put_inj pre (.inl rfl)
  have seed := Digest64.toBytes_injective words
  subst d' r'
  rfl

private def marker : FullAddr → ℕ
  | .inl (.start _) => 101
  | .inl (.bind _) => 111
  | .inl (.step _) => 116
  | .inr _ => 114

private theorem marker_eq (a : FullAddr) :
    ((fullLabel a).1[11]?.getD 0).toNat = marker a := by
  rcases a with (x|x|x)|x <;> rfl

section
attribute [local irreducible] payload parts

theorem fullLabel_injective : Function.Injective fullLabel := by
  intro x y h
  have equal : marker x = marker y := by rw [← marker_eq,← marker_eq,h]
  unfold fullLabel at h
  obtain ⟨_,msg⟩ := Prod.mk.inj h
  rcases x with (a|a|a)|a <;> rcases y with (b|b|b)|b <;>
    simp only [marker] at equal <;> try contradiction
  · exact congrArg (fun k => Sum.inl (Key.start k)) (start_inj (x := a) (y := b) msg)
  · exact congrArg (fun k => Sum.inl (Key.bind k)) (bind_inj (x := a) (y := b) msg)
  · exact congrArg (fun k => Sum.inl (Key.step k)) (step_inj (x := a) (y := b) msg)
  · exact congrArg Sum.inr (draw_inj (a := a) (b := b) msg)

end

theorem fullLabel_size (a : FullAddr) :
    (fullLabel a).1.size = 16 ∧ (fullLabel a).2.size ≤ 2^20 + 380 := by
  constructor
  · rcases a with (x|x|x)|x <;> rfl
  · rcases a with (s|b|m)|⟨⟨_,d⟩,i⟩
    · change (put (put (put (put .empty s.ctx) s.root.toBytes) s.air)
        (le 4 s.nonce.val)).size ≤ _
      simp only [put_size,s.ctxSize,Digest64.toBytes_size,le_size,ByteArray.size_empty]
      have h := s.airBound
      omega
    · change (put (put .empty b.seed.toBytes) b.reports).size ≤ _
      rw [put_size,put_size,b.size,Digest64.toBytes_size,ByteArray.size_empty]
      decide
    · change (put (put (put .empty m.prev.toBytes) (le 4 m.index.val)) (body m)).size ≤ _
      simp only [put_size,Digest64.toBytes_size,body,ByteArray.size_append,le_size,
        ByteArray.size_empty]
      decide
    · change (put (put (put .empty d.toBytes) (le 4 3)) (le 4 i.val)).size ≤ _
      simp only [put_size,Digest64.toBytes_size,le_size,ByteArray.size_empty]
      decide

end Cryptix.CertiAkita.LinkDigest
