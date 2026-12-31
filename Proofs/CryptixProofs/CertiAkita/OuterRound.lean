import Cryptix.CertiAkita.OuterRound
import CryptixProofs.CertiAkita.Fp128Ext
import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Algebraic and sampling error for the quadratic-field outer round

The reference polynomial at a query must be determined independently of
the answer. Count in the entire 512-bit answer register, including failed
work and failed coordinate decodings.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle Polynomial
open scoped Classical
set_option exponentiation.threshold 512

def polynomial : List Ext → Polynomial Ext
  | [] => 0
  | a :: as => C a + X * polynomial as

theorem polynomial_eval (cs : List Ext) (r : Ext) :
    (polynomial cs).eval r = (horner r cs) := by
  induction cs <;> simp [polynomial, horner, *]

private theorem polynomial_degree (x : Ext) (cs : List Ext) :
    (polynomial (x :: cs)).natDegree ≤ cs.length := by
  induction cs generalizing x with
  | nil => simp [polynomial]
  | cons a as ih =>
    rw [polynomial, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [Nat.add_comm as.length]
    exact Nat.add_le_add natDegree_X_le (ih a)

def Message.poly (m : Message) (claim : Ext) :=
  polynomial (m.constant :: m.linear claim :: m.higher)

theorem Message.eval (m : Message) (claim r : Ext) :
    (m.poly claim).eval r = (m.next claim r) :=
  polynomial_eval _ _

theorem Message.degree (m : Message) (claim : Ext) :
    (m.poly claim).natDegree ≤ m.higher.length + 1 := polynomial_degree _ _

theorem Message.endpoints (m : Message) (claim : Ext) :
    (m.poly claim).eval 0 + (m.poly claim).eval 1 = claim := by
  rw [m.eval, m.eval]
  simp only [next, horner, linear, zero_mul, one_mul]
  ring

private theorem roots {K : Type} [Field K] {a t : Polynomial K}
    {n : ℕ} (ha : a.natDegree ≤ n) (ht : t.natDegree ≤ n) (hne : a ≠ t) :
    ∃ s : Finset K, s.card ≤ n ∧ ∀ r, a.eval r = t.eval r → r ∈ s := by
  refine ⟨(a-t).roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_sub_le _ _).trans (max_le ha ht)))
  · intro r h
    rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne)]
    exact show (a-t).eval r = 0 by rw [eval_sub, h, sub_self]

theorem Message.roots (m : Message) (claim : Ext) (t : Polynomial Ext)
    (n : ℕ) (hm : m.higher.length + 1 ≤ n) (ht : t.natDegree ≤ n)
    (bad : claim ≠ t.eval 0 + t.eval 1) :
    ∃ s : Finset Ext, s.card ≤ n ∧ ∀ r, m.next claim r = t.eval r → r ∈ s := by
  have ne : m.poly claim ≠ t := fun e => bad (by rw [← m.endpoints claim, e])
  obtain ⟨s,hs,h⟩ := OuterRound.roots ((m.degree claim).trans hm) ht ne
  exact ⟨s,hs,fun r he => h r ((m.eval claim r).trans he)⟩

private def widen (x : F) : Qrom.Word :=
  ⟨x.val, lt_trans x.isLt (by decide : q < 2^128)⟩

private def join (v : Ext × Fin (2^116) × Qrom.Word) : Digest64 :=
  let a := v.1
  Qrom.words.symm (widen a.re, widen a.im,
    ⟨v.2.1.val, lt_trans v.2.1.isLt (by decide : (2:ℕ)^116 < 2^128)⟩, v.2.2)

private theorem draw_preimage (d : Digest64) (r : Ext) (h : draw? d = some r) :
    ∃ a b, join (r,a,b) = d := by
  unfold draw? at h
  dsimp only at h
  split at h <;> try contradiction
  next hw =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    refine ⟨⟨_,hw⟩, (Qrom.unpack d).2.2.2, ?_⟩
    exact Qrom.words.symm_apply_apply d

private theorem cover_rate {α β : Type} [Fintype β] (hb : Fintype.card β = 2^244)
    (f : α × β → Digest64) (s : Finset α) (n : ℕ) (hs : s.card ≤ n)
    (P : Digest64 → Prop) (h : ∀ d, P d → ∃ r ∈ s, ∃ t, f (r,t) = d) :
    FractionLE P ((n : ℝ) / 2^268) := by
  let cover := s ×ˢ (Finset.univ : Finset β)
  refine ⟨cover.image f, ?_, ?_⟩
  · have bound : (cover.image f).card ≤ n * 2^244 := by
      refine Finset.card_image_le.trans ?_
      simp only [cover, Finset.card_product, Finset.card_univ, hb]
      exact Nat.mul_le_mul_right _ hs
    rw [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ (n : ℝ) * 2^244 := by exact_mod_cast bound
      _ = _ := by rw [show (512 : ℕ) = 268 + 244 by rfl, pow_add]; field_simp
  · intro d hd
    obtain ⟨r,hr,t,he⟩ := h d hd
    exact Finset.mem_image.mpr ⟨(r,t), Finset.mem_product.mpr ⟨hr,Finset.mem_univ _⟩, he⟩

/-- A joint bound with the work test on the very same digest. -/
theorem draw_rate (s : Finset Ext) (n : ℕ) (hs : s.card ≤ n) :
    FractionLE (fun d => ∃ r : Ext, draw? d = some r ∧ r ∈ s)
      ((n : ℝ) / 2^268) := by
  refine cover_rate ?_ join s n hs _ ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, Qrom.Word, ← pow_add]
  · rintro d ⟨r,h,hr⟩
    obtain ⟨a,b,he⟩ := draw_preimage d r h
    exact ⟨r,hr,(a,b),he⟩

/-- A false incoming claim becomes correct at the sampled point. -/
def Request.miss (x : Request) (t : Polynomial Ext) (d : Digest64) : Prop :=
  x.claim ≠ t.eval 0 + t.eval 1 ∧
    ∃ r y : Ext, x.reply? d = some (r,y) ∧ y = t.eval r

theorem Request.miss_rate (x : Request) (t : Polynomial Ext)
    (ht : t.natDegree ≤ x.stage.degree) :
    FractionLE (x.miss t) (5 / 2^268) := by
  by_cases h : ∃ d, x.miss t d
  · obtain ⟨d,hbad,r,y,hr,_⟩ := h
    obtain ⟨m,hm,_⟩ := Option.bind_eq_some_iff.mp hr
    have hd := (x.stage.parse_iff x.packet m).mp hm
    obtain ⟨s,hsmall,hit⟩ := m.roots x.claim t x.stage.degree hd.1.le ht hbad
    have rate := draw_rate s 5 (hsmall.trans x.stage.degree_le)
    rw [Nat.cast_ofNat] at rate
    refine rate.mono_left ?_
    rintro d' ⟨_,r',y',reply,he⟩
    simp only [reply?, hm, bind, Option.bind_some] at reply
    obtain ⟨a,ha,eq⟩ := Option.bind_eq_some_iff.mp reply
    cases eq
    exact ⟨_,ha, hit _ he⟩
  · exact (FractionLE.false.mono_left (fun d hd => h ⟨d,hd⟩)).mono_right (by positivity)

end Cryptix.CertiAkita.OuterRound
