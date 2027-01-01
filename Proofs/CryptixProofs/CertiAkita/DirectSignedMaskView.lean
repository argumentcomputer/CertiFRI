import CryptixProofs.CertiAkita.DirectExtractRepeatDirect
import CryptixProofs.CertiAkita.DirectOracleSplit

/-!
# Hiding one physical signed lane per seed

Each fold occupies its own personalization in the same oracle.
The picker sees the complementary addresses, including the other
fold. The masked view hides only the selected index of each seed,
preserving even unused indices of the smaller profiles.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.SignedMask

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open DigitCheck (Edge)
open QuadShell (Challenge)
open Qrom (Prover probability xor)
open scoped Classical

abbrev Pick := Hash → Digest64 → Fin 1024
abbrev Target := Digest64 → Fin 1024 → Challenge

def addr (e : Edge) (d : Digest64) (i : Fin 1024) : Space :=
  ⟨Extract.label e,framed [d.toBytes,Fp128.le 8 i.val],by cases e <;> rfl,by
    rw [DigitCheck.frame_size,DigitCheck.frame_size,Digest64.toBytes_size,
      Fp128.le_size,DigitCheck.frame_nil]
    decide⟩

def draw (e : Edge) (H : Hash) (d : Digest64) (i : Fin 1024) :=
  QuadShell.draw (H (addr e d i))

theorem site_addr (v : Extract.Site) (i : Fin v.width) :
    addr v.edge v.seed (i.castLE (Extract.width_cap v).2) = v.addr i := rfl

theorem draw_blake (e : Edge) (d : Digest64) (i : Fin 1024) :
    draw e blake d i =
      match e with
      | .first => lane d i.val
      | .second => Second.lane d i.val := by
  cases e <;> rfl

theorem label_injective : Function.Injective Extract.label := by
  intro e f h
  have ne : Extract.label .first ≠ Extract.label .second := by decide +kernel
  cases e <;> cases f
  · rfl
  · exact False.elim (ne h)
  · exact False.elim (ne h.symm)
  · rfl

theorem addr_injective {e : Edge} {d d' : Digest64} {i i' : Fin 1024}
    (same : addr e d i = addr e d' i') : d = d' ∧ i = i' := by
  have eq := DigitCheck.frame_inj (addr e d i).messageBound (congrArg Space.message same)
  simp only [List.cons.injEq] at eq
  exact ⟨Digest64.toBytes_injective eq.1,Fin.ext (DigitCheck.layout_word
    (i.isLt.trans (by decide)) (i'.isLt.trans (by decide)) eq.2.1)⟩

theorem addr_unique {e f : Edge} {d d' : Digest64} {i i' : Fin 1024}
    (same : addr e d i = addr f d' i') : e = f ∧ d = d' ∧ i = i' := by
  have eq : e = f := label_injective (congrArg Space.personal same)
  subst f
  exact ⟨rfl,addr_injective same⟩

def lanes (e : Edge) (z : Space) := z.personal = Extract.label e

def rest (e : Edge) : Hash → Hash := OracleSplit.hide (lanes e)

def Chosen (e : Edge) (index : Digest64 → Fin 1024) (z : Space) : Prop :=
  ∃ d, addr e d (index d) = z

def mask (e : Edge) (pick : Pick) (H : Hash) : Hash :=
  OracleSplit.hide (Chosen e (pick (rest e H))) H

theorem chosen_iff (e : Edge) (index : Digest64 → Fin 1024) (d : Digest64) (i : Fin 1024) :
    Chosen e index (addr e d i) ↔ i = index d := by
  constructor
  · rintro ⟨a,eq⟩
    obtain ⟨rfl,h⟩ := addr_injective eq
    exact h.symm
  · rintro rfl
    exact ⟨d,rfl⟩

theorem Chosen.live {e : Edge} {index : Digest64 → Fin 1024} {z : Space}
    (h : Chosen e index z) : lanes e z := by
  obtain ⟨d,rfl⟩ := h
  rfl

theorem rest_off (e : Edge) (H : Hash) {z : Space} (off : z.personal ≠ Extract.label e) :
    rest e H z = H z := OracleSplit.outside (lanes e) off H

theorem rest_other {e f : Edge} (ne : f ≠ e) (H : Hash) (d : Digest64) (i : Fin 1024) :
    rest e H (addr f d i) = H (addr f d i) :=
  rest_off e H (fun eq => ne (label_injective eq))

theorem mask_off (e : Edge) (pick : Pick) (H : Hash) {z : Space}
    (off : z.personal ≠ Extract.label e) : mask e pick H z = H z :=
  OracleSplit.outside (Chosen e (pick (rest e H))) (fun hit => off hit.live) H

theorem rest_mask (e : Edge) (pick : Pick) (H : Hash) :
    rest e (mask e pick H) = rest e H := by
  funext z
  by_cases h : lanes e z
  · simp only [rest,OracleSplit.hide,ite_eq_left h]
  · exact (rest_off e _ h).trans ((mask_off e pick H h).trans (rest_off e H h).symm)

theorem mask_self (e : Edge) (pick : Pick) (H : Hash) (d : Digest64) :
    mask e pick H (addr e d (pick (rest e H) d)) = Digest64.zero := by
  rw [mask,OracleSplit.hide,ite_eq_left ((chosen_iff e _ _ _).mpr rfl)]

theorem mask_other (e : Edge) (pick : Pick) (H : Hash) (d : Digest64) (i : Fin 1024)
    (ne : i ≠ pick (rest e H) d) :
    mask e pick H (addr e d i) = H (addr e d i) :=
  OracleSplit.outside _ (mt (chosen_iff e _ d i).mp ne) H

end Cryptix.CertiAkita.Direct.SignedMask
