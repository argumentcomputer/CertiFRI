import CryptixProofs.CertiAkita.LinkPathTest

/-!
# Isolate one fresh counter row in a genuine transcript

All previous challenge values remain functions of the submitted bytes,
the recorded absorptions and the frozen rows. A repeated final digest
is handled by the collision event of the same recorded chain.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Key Full)
open Qrom.Chain (Color Frozen overlay)
open LinkRound (step)

def frozen (G : Frozen 15) : Rows := fun d i => G (d,i)

variable {L : Policy} {p : Input} {H : Full} {color : Color} {G : Frozen 15}
  {j : ℕ} {D : Database}

theorem recover_step (L : Policy) (p : Input) (H : Full) (get : Rows) (j : ℕ) :
    recover L get (keys p H (j+1)) (state p H (j+1)) = (do
      let (t,s) ← recover L get (keys p H j) (state p H j)
      let r ← LinkDigest.read (get (state p H (j+1)))
      return (t,step s (p.coeffs j).1 (p.coeffs j).2 r)) := rfl

theorem recover_frozen (L : Policy) (H : Full) (G : Frozen 15)
    (others : ∀ d ∈ prior p H j, color d ≠ 0) :
    recover L (rows (overlay color H G)) (keys p H j) (state p H j) =
      recover L (frozen G) (keys p H j) (state p H j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have cold := others _ (prior_mem _ _ (Nat.lt_succ_self j))
    have eq : rows (overlay color H G) (state p H (j+1)) = frozen G (state p H (j+1)) :=
      funext (Qrom.Chain.overlay_frozen H G cold)
    have smaller : ∀ d ∈ prior p H j, color d ≠ 0 := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
      exact others _ (prior_mem _ _ ((List.mem_range.mp hi).trans (Nat.lt_succ_self _)))
    rw [recover_step,recover_step,ih smaller,eq]

theorem event_iff (L : Policy) (p : Input) (H : Full) (j : ℕ) :
    event L p H j ↔
      ∃ t s, recover L (rows H) (keys p H j) (state p H j) = some (t,s) ∧
        checkRow t s (message p j (state p H j)) (rows H (state p H (j+1))) := by
  rfl

theorem separated (bound : j < 32)
    (hit : event L p (overlay color H G) j)
    (good : Good p (overlay color H G) j color)
    (record : Recorded p H (j+1) D) (clean : ¬ Qrom.Linked.clash Qrom.Chain.level D) :
    test L (frozen G) (keys p H (j+1)) (rows H (state p H (j+1))) := by
  unfold Good at good
  rw [(overlay_keys p H color G (j+1)).2,prior_overlay] at good
  obtain ⟨red,cold⟩ := good (record.fresh bound clean)
  have eq : rows (overlay color H G) (state p H (j+1)) = rows H (state p H (j+1)) :=
    funext (Qrom.Chain.overlay_red H G red)
  rw [event_iff,(overlay_keys p H color G j).1,(overlay_keys p H color G j).2,
    (overlay_keys p H color G (j+1)).2,recover_frozen L H G cold,eq] at hit
  exact hit

end Cryptix.CertiAkita.LinkPath
