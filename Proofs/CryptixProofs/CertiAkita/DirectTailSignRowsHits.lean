import CryptixProofs.CertiAkita.DirectTailSignRowsLists

/-!
# Coverage of the signed comparison alternatives

A smaller observed bound can be enlarged to the common profile
bound while preserving the actual setup reads and both matrix
inputs. This applies separately to each image and response row.
The previous digit rows keep their original bounds.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open QuadSuccessor (Columns Path)
open DigitCheck (shape)
open Product.Physical
open Rows (FConflict HConflict ZConflict pathF pathH honestF PathDisagreement)

variable {a : Profile} {s v u v' u' : Array F} {r r' : ℕ}

private theorem enlarge {d n : ℕ} {x y : Columns d n} (le : r ≤ r')
    (hit : Pair.SharedRow s x y r) : Pair.SharedRow s x y r' :=
  ⟨hit.1,hit.2.different,hit.2.same,fun i k => (hit.2.short i k).trans le⟩

private theorem path_hit {m b main bits w : ℕ} (x y : Path w)
    (pin : QuadSetup.Receipt a.capacity s)
    (mainShape : RowShape a 256 (8*w) main)
    (first : RowShape a 32 1024 bits) (second : RowShape a 16 256 bits)
    (lm : m ≤ main) (lb : b ≤ bits) (hit : PathDisagreement s x y m b) :
    ∃ o ∈ pathRows a main bits x y, RowScore a s o := by
  unfold pathRows
  rcases hit with h|h|h
  · exact ⟨_,List.Mem.head _,rfl,pin,mainShape,enlarge lm h⟩
  · exact ⟨_,List.Mem.tail _ (.head _),rfl,pin,first,enlarge lb h⟩
  · exact ⟨_,List.Mem.tail _ (.tail _ (.head _)),rfl,pin,second,enlarge lb h⟩

theorem solo_F (ch : ℕ → QuadShell.Challenge) (pin : QuadSetup.Receipt a.capacity s)
    (le : r ≤ R a) (hit : FConflict a s v u r) :
    ∃ o ∈ soloRows a s v u ch, RowScore a s o := by
  obtain ⟨o,mem,ok⟩ := path_hit (pathF a u) (honestF a s v) pin .image .imageFirst
    .imageSecond (Nat.add_le_add_right le 8) (Nat.add_le_add_right le 1) hit
  exact ⟨o,List.mem_append.mpr (.inl mem),ok⟩

theorem solo_Z {h : Header} {ch : ℕ → QuadShell.Challenge}
    (pin : QuadSetup.Receipt h.a.capacity s) (le : r ≤ R h.a)
    (hit : ZConflict h s v u ch r) :
    ∃ o ∈ soloRows h.a s v u ch, RowScore h.a s o := by
  unfold soloRows
  exact ⟨_,List.mem_append.mpr (.inr (List.Mem.head _)),rfl,pin,.response,
    enlarge (Nat.add_le_add_right le (height h.a)) hit⟩

theorem twin_H (v v' : Array F) (pin : QuadSetup.Receipt a.capacity s)
    (le : r ≤ R a) (le' : r' ≤ R a) (hit : HConflict a s u u' r r') :
    ∃ o ∈ twinRows a s v u v' u', RowScore a s o := by
  have both : r+r' ≤ 2*R a := by omega
  obtain ⟨o,mem,ok⟩ := path_hit (pathH a u) (pathH a u') pin .opening .openingFirst
    .openingSecond both both hit
  exact ⟨o,List.mem_append.mpr (.inr mem),ok⟩

private theorem from_digit {o : Pair.Output} (pin : QuadSetup.Receipt a.capacity s)
    (mem : o ∈ Pair.digitOutputs (shape .second a) s v v' 8)
    (old : Pair.Score s 8 o) : RowScore a s o := by
  rw [Pair.digitOutputs,List.mem_append] at mem
  rcases mem with block|path
  · obtain ⟨_,rfl⟩ := List.mem_ofFn.mp block
    exact ⟨rfl,pin,.digit,old.2.2⟩
  · simp only [Pair.pathOutputs,List.mem_cons,List.not_mem_nil,or_false] at path
    rcases path with rfl|rfl|rfl
    · exact ⟨rfl,pin,.narrow,old.2.2⟩
    · exact ⟨rfl,pin,.firstBits,old.2.2⟩
    · exact ⟨rfl,pin,.secondBits,old.2.2⟩

theorem twin_digit (u u' : Array F) (pin : QuadSetup.Receipt a.capacity s)
    (hit : ExtractRegistry.Conflict (shape .second a) s 8 v v') :
    ∃ o ∈ twinRows a s v u v' u', RowScore a s o := by
  have old : QuadSetup.Receipt (Pair.setupSize (shape .second a).wide) s := by
    rw [show Pair.setupSize (shape .second a).wide = a.capacity from Pair.shape_size a]
    exact pin
  obtain ⟨o,mem,ok⟩ := Pair.digit_wins _ s v v' old hit
  exact ⟨o,List.mem_append.mpr (.inl mem),from_digit pin mem ok⟩

end Cryptix.CertiAkita.Direct.Tail.Sign
