import CryptixProofs.CertiAkita.MeterCompileFront

/-!
# The pinned outer APQ2 guard

On normalized slots, wire 323's presence bit tests the full 324-byte
minimum. The measured format already guarantees the strict 100,000-byte
upper bound. The 32 tag bits and 2,048 commitment bits determine the
remaining comparisons. No supplied claim is hard-coded.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile.APQ2.Front

open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)

attribute [local irreducible] Fp128.commit Fp128.encode Example.commitment
  Example.pin? Public.parse? Public.header Digest64.toBytes

variable {n : ℕ} (out : Packet.Wires n cap) (t : Test n)

def Disjoint := ∀ p, t.safe (out p)

def code := t.code (out (323,0)) (labels out)

def run (m : Word n) := BitOp.run (code out t) m

def commands := (code out t).map Command.bit

theorem counts :
    (checks (tag out) Public.header).length = 32 ∧
    (checks (commitment out) (Fp128.encode Example.commitment)).length = 2048 ∧
    (labels out).length = 2080 := by
  rw [labels,List.length_append,checks_length,checks_length]
  exact ⟨rfl,rfl,rfl⟩

theorem cost : (commands out t).length = 6243 := by
  rw [commands,List.length_map,code,Test.code_length,(counts out).2.2]

theorem executed (bus : Bus Ports.keyWidth Digest64 n) (H : Public.Hash) (m : Word n) :
    Command.run Ports bus H (commands out t) m = some ⟨run out t m,[],6243⟩ := by
  have len := cost out t
  rw [commands,List.length_map] at len
  rw [commands,local_commands,len]
  rfl

variable {out t} {m : Word n} {bs : ByteArray} {s : FirstFold.Setup}

theorem labels_safe (free : Disjoint out t) : ∀ x ∈ labels out, t.safe x.1 := by
  rw [labels,List.forall_mem_append]
  have lo : ∀ p, t.safe (tag out p) := fun p => free (Fin.castAdd 99995 p.1,p.2)
  have hi : ∀ p, t.safe (commitment out p) := fun p =>
    free (Fin.natAdd 4 (Fin.natAdd 64 (Fin.castAdd 99675 p.1)),p.2)
  exact ⟨checks_safe (out := tag out) lo _,checks_safe (out := commitment out) hi _⟩

theorem clean (free : Disjoint out t) (emits : Packet.Emits out m bs) :
    Packet.Emits out (run out t m) bs ∧ run out t m t.tmp = false := by
  refine ⟨⟨emits.1,fun p => ?_⟩,t.cleared _ _ _⟩
  exact (t.unchanged m _ _ (free p)).trans (emits.2 p)

theorem decides (pin : Example.pin? = some s) (free : Disjoint out t)
    (emits : Packet.Emits out m bs) :
    run out t m t.flag = true ↔
      ∃ st b, Public.parse? bs = some (st,b) ∧ Public.matchesTable s PublicFixture.table st :=
  (t.result m _ _ (labels_safe free)).trans (checks_iff_pass pin emits)

theorem accepted (pin : Example.pin? = some s) (free : Disjoint out t)
    (emits : Packet.Emits out m bs) (yes : run out t m t.flag = true)
    (ctx : Digest64 → OuterGkr.Context) :
    ∃ st b, Fields out (run out t m) st b ∧ st.cm = Example.commitment ∧
      Public.extract s ctx PublicFixture.table bs =
        Family.extract s (Public.contextOf ctx) PublicFixture.table st b := by
  obtain ⟨st,b,read,valid⟩ := (decides pin free emits).mp yes
  refine ⟨st,b,(parse_iff (clean free emits).1 st b).mp read,
    (matches_iff pin st).mp valid,?_⟩
  rw [Public.extract,read]
  exact ite_eq_left valid

theorem rejected (pin : Example.pin? = some s) (free : Disjoint out t)
    (emits : Packet.Emits out m bs) (no : run out t m t.flag = false)
    (ctx : Digest64 → OuterGkr.Context) :
    Public.extract s ctx PublicFixture.table bs = .pure none := by
  rw [Public.extract]
  cases read : Public.parse? bs with
  | none => rfl
  | some p =>
    obtain ⟨st,b⟩ := p
    have bad : ¬Public.matchesTable s PublicFixture.table st := fun valid =>
      Bool.noConfusion (no.symm.trans ((decides pin free emits).mpr ⟨st,b,read,valid⟩))
    exact ite_eq_right bad

def layout (space : cap*9+2 ≤ n) : Packet.Wires n cap :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))

def control (space : cap*9+2 ≤ n) : Test n :=
  ⟨⟨cap*9,by omega⟩,⟨cap*9+1,by omega⟩,by intro eq; have := congrArg Fin.val eq; simp at this⟩

theorem placed (space : cap*9+2 ≤ n) : Disjoint (layout space) (control space) := by
  intro p
  have low : (layout space p).val < cap*9 := (finProdFinEquiv p).isLt
  constructor <;> intro eq <;> rw [eq] at low <;> simp [control] at low

end Cryptix.CertiAkita.Meter.Compile.APQ2.Front
