import CryptixProofs.CertiAkita.QuadPathSpaceKey

/-!
# Two injective views of the same quadratic chain

Both views retain the same absorption inputs. The post-report
view uses draw indices zero through two. The per-round view uses
index three. All draw queries have trial index zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open LinkCoin (counter counter_size tagCode)

def parent : Key → Space
  | .start s => LinkDigest.place (.inl (.start s))
  | .bind b =>
    ⟨"IX.Akita.QBody01".toUTF8,bindInput b,rfl,by rw [bind_size]; decide⟩
  | .step m =>
    ⟨"IX.Akita.QStep01".toUTF8,stepInput m,rfl,by rw [step_size]; decide⟩

def drawPlace (d : Digest64) (i : ℕ) : Space :=
  ⟨"IX.Akita.QDraw01".toUTF8,counter d i 0,rfl,by rw [counter_size]; decide⟩

def sessionPlace (r d : P3.Digest64) : Space :=
  ⟨"IX.Akita.QOpen01".toUTF8,payload [r.toBytes,d.toBytes],rfl,by
    change (put (put .empty r.toBytes) d.toBytes).size ≤ _
    rw [put_size,put_size,P3.Digest64.toBytes_size,P3.Digest64.toBytes_size,
      ByteArray.size_empty]
    decide⟩

def marker : Key → ℕ
  | .start _ => 267
  | .bind _ => 243
  | .step _ => 282

theorem parent_code (a : Key) : tagCode (parent a) = marker a := by
  cases a <;> rfl

private theorem drawTag : LinkCoin.code "IX.Akita.QDraw01".toUTF8 = 250 := by decide +kernel
private theorem openTag : LinkCoin.code "IX.Akita.QOpen01".toUTF8 = 270 := by decide +kernel

theorem draw_code (d : Digest64) (i : ℕ) : tagCode (drawPlace d i) = 250 := by
  have tag : (drawPlace d i).personal = "IX.Akita.QDraw01".toUTF8 := rfl
  rw [tagCode,tag,drawTag]

theorem session_code (r d : P3.Digest64) : tagCode (sessionPlace r d) = 270 := by
  have tag : (sessionPlace r d).personal = "IX.Akita.QOpen01".toUTF8 := rfl
  rw [tagCode,tag,openTag]

theorem bind_message (b : Bind) : (parent (.bind b)).message = bindInput b := rfl
theorem step_message (m : Message) : (parent (.step m)).message = stepInput m := rfl
theorem draw_message (d : Digest64) (i : ℕ) : (drawPlace d i).message = counter d i 0 := rfl

attribute [local irreducible] bindInput stepInput counter payload

theorem parent_injective : Function.Injective parent := by
  intro x y same
  have mark : marker x = marker y := by rw [← parent_code,← parent_code,same]
  rcases x with a|a|a <;> rcases y with b|b|b <;> simp only [marker] at mark <;>
    try contradiction
  · have equal : (Sum.inl (LinkDigest.Key.start a) : LinkDigest.FullAddr) =
        .inl (LinkDigest.Key.start b) := LinkDigest.place.injective same
    exact congrArg Key.start (LinkDigest.Key.start.inj (Sum.inl.inj equal))
  · have raw := congrArg Space.message same
    rw [bind_message,bind_message] at raw
    exact congrArg Key.bind (bind_injective raw)
  · have raw := congrArg Space.message same
    rw [step_message,step_message] at raw
    exact congrArg Key.step (step_injective raw)

theorem draw_injective {d e : Digest64} {i j : Fin 32}
    (same : drawPlace d i.val = drawPlace e j.val) : d = e ∧ i = j := by
  have msg := congrArg Space.message same
  rw [draw_message,draw_message] at msg
  obtain ⟨a,b,_⟩ := LinkCoin.counter_inj (d := d) (e := e) (j := i) (k := j)
    (i := 0) (r := 0) msg
  exact ⟨a,b⟩

theorem draw_ne_parent (d : Digest64) (i : ℕ) (a : Key) : drawPlace d i ≠ parent a := by
  intro same
  have code := congrArg tagCode same
  rw [draw_code,parent_code] at code
  cases a <;> simp only [marker] at code <;> contradiction

private def indexed {k : ℕ} (index : Fin (k+1) ↪ Fin 32) :
    Qrom.Chain.Address Key k ↪ Space where
  toFun
    | .inl a => parent a
    | .inr (((),d),i) => drawPlace d (index i).val
  inj' := by
    rintro (a|⟨⟨⟨⟩,d⟩,i⟩) (b|⟨⟨⟨⟩,e⟩,j⟩) h
    · exact congrArg Sum.inl (parent_injective h)
    · exact False.elim (draw_ne_parent e (index j).val a h.symm)
    · exact False.elim (draw_ne_parent d (index i).val b h)
    · obtain ⟨rfl,eq⟩ := draw_injective (d := d) (e := e) (i := index i) (j := index j) h
      obtain rfl := index.injective eq
      rfl

def place : Addr ↪ Space :=
  indexed (k := 0) ⟨fun _ => 3,fun _ _ _ => Fin.ext (by omega)⟩

def postPlace : PostAddr ↪ Space :=
  indexed (k := 2) ⟨fun i => ⟨i.val,by omega⟩,by
    intro i j eq
    have same := congrArg Fin.val eq
    exact Fin.ext same⟩

theorem place_parent (a : Key) : place (.inl a) = parent a := rfl

theorem post_parent (a : Key) : postPlace (.inl a) = parent a := rfl

theorem place_draw (d : Digest64) (i : Fin 1) :
    place (.inr (((),d),i)) = drawPlace d 3 := rfl

theorem post_draw (d : Digest64) (i : Fin 3) :
    postPlace (.inr (((),d),i)) = drawPlace d i.val := rfl

end Cryptix.CertiAkita.QuadPath
