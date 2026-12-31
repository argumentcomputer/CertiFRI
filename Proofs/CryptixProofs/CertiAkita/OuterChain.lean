import Cryptix.CertiAkita.OuterDense
import CryptixProofs.CertiAkita.OuterRound
import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Replay the quadratic sum-check chain in the quantum random oracle model

The measured prover selects the anchor, incoming claim and proof bytes.
The anchor must determine a fixed reference function. The query itself
carries its entire partial evaluation point, so the remaining Boolean
sum is a function of the key alone.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle Polynomial
open scoped Classical
set_option exponentiation.threshold 512

variable {s : Stage} {n : ℕ}

private def Key.index (k : Key s n) :
    Fin (162 + s.size + n*32 + 1) × (Fin (162 + s.size + n*32) → Fin 256) :=
  (⟨k.input.size, by rw [Key.input_size]; have := k.bound; omega⟩,
    fun i => (k.input[i.val]?.getD 0).toFin)

private theorem Key.index_injective : Function.Injective (Key.index (s := s) (n := n)) := by
  intro x y h
  obtain ⟨hsize,hb⟩ := Prod.mk.inj h
  have sz : x.input.size = y.input.size := congrArg Fin.val hsize
  apply Key.input_injective
  apply ByteArray.ext_getElem sz
  intro i hi hj
  have iBound : i < 162 + s.size + n*32 := by
    rw [Key.input_size] at hi
    have := x.bound
    omega
  have v := congrArg UInt8.ofFin (congrFun hb ⟨i, iBound⟩)
  simpa only [getElem?_pos x.input i hi, getElem?_pos y.input i hj, Option.getD_some,
    UInt8.ofFin_toFin] using v

noncomputable instance Key.finite : Fintype (Key s n) :=
  Fintype.ofInjective Key.index Key.index_injective

def Key.blank (s : Stage) (n : ℕ) : Key s n :=
  ⟨.zero,.zero,0,⟨Array.replicate s.size 0⟩,[],by exact Array.size_replicate, Nat.zero_le _⟩

/-- At every partial evaluation point the next honest univariate sum
has the verifier's degree bound. The point can contain arbitrary scalars. -/
def LowDegree (s : Stage) (n : ℕ) (f : List Ext → Ext) : Prop :=
  ∀ (xs : List Ext) (j : ℕ), xs.length + (j+1) = n →
    ∃ p : Polynomial Ext, p.natDegree ≤ s.degree ∧
      ∀ r : Ext, p.eval r = cube f j (xs ++ [r])

abbrev Tables := Digest64 → List Ext → Ext

def Key.mark (f : Tables) (k : Key s n) (d : Digest64) : Prop :=
  k.past.length < n ∧
  k.claim ≠ cube (f k.anchor) (n - k.past.length) k.past ∧
  ∃ r y, k.request.reply? d = some (r,y) ∧
    y = cube (f k.anchor) (n - k.past.length - 1) (k.past ++ [r])

theorem Key.mark_rate (f : Tables) (hf : ∀ a, LowDegree s n (f a)) (k : Key s n) :
    FractionLE (k.mark f) (5 / 2^268) := by
  by_cases h : k.past.length < n
  · let j := n - k.past.length - 1
    obtain ⟨p,hp,ev⟩ := hf k.anchor k.past j (by dsimp only [j]; omega)
    refine (k.request.miss_rate p hp).mono_left ?_
    rintro d ⟨_,bad,r,y,reply,ok⟩
    rw [show n - k.past.length = j + 1 by dsimp only [j]; omega, cube] at bad
    exact ⟨by rw [ev,ev]; exact bad, r,y,reply,ok.trans (ev r).symm⟩
  · exact (FractionLE.false.mono_left (fun _ hd => h hd.1)).mono_right (by positivity)

abbrev Program (s : Stage) (n : ℕ) := OracleComp (fun _ : Key s n => Digest64) (Option Result)

def Claim.steps (c : Claim) (s : Stage) (n : ℕ) :
    ℕ → Digest64 → List Ext → Ext → Program s n
  | 0, link, past, v => .pure (some ⟨link,past,v⟩)
  | j+1, link, past, v =>
    let b := c.frame s past.length
    if h : b.size = s.size ∧ past.length ≤ n then
      let k : Key s n := ⟨c.anchor, link, v, b, past, h.1, h.2⟩
      .queryBind k fun d =>
        match k.request.reply? d with
        | none => .pure none
        | some (r,y) => c.steps s n j d (past ++ [r]) y
    else .pure none

theorem Claim.steps_run (c : Claim) (H : Key s n → Digest64) (j : ℕ)
    (link : Digest64) (past : List Ext) (v : Ext) :
    (c.steps s n j link past v).run H = c.walk H j link past v := by
  induction j generalizing link past v with
  | zero => rfl
  | succ j ih =>
    rw [steps, walk]
    dsimp only
    split
    · rw [OracleComp.run_queryBind]
      split <;> simp_all only [Option.bind_none, Option.bind_some, bind, OracleComp.run_pure]
    · rfl

theorem Claim.steps_cost (c : Claim) (s : Stage) (n j : ℕ)
    (link : Digest64) (past : List Ext) (v : Ext) :
    (c.steps s n j link past v).QueryBound j := by
  induction j generalizing link past v with
  | zero => trivial
  | succ j ih =>
    rw [steps]
    dsimp only
    split
    · intro d
      dsimp only
      split
      · trivial
      · apply ih
    · trivial

theorem Claim.find_mark (c : Claim) (f : Tables) (H : Key s n → Digest64) (j : ℕ)
    (link : Digest64) (past : List Ext) (v : Ext) (len : past.length + j = n)
    (wrong : v ≠ cube (f c.anchor) j past) {out : Result}
    (run : c.walk H j link past v = some out) (good : out.value = f c.anchor out.point) :
    ∃ k d, (k,d) ∈ OracleReplay.trace H (c.steps s n j link past v) ∧ k.mark f d := by
  induction j generalizing link past v with
  | zero =>
    rw [walk, Option.some.injEq] at run
    subst out
    exact (wrong good).elim
  | succ j ih =>
    rw [walk] at run
    rw [steps]
    dsimp only at run ⊢
    split at run
    · next h =>
      rw [dite_eq_left h, OracleReplay.trace]
      let k : Key s n := ⟨c.anchor, link, v, c.frame s past.length, past, h.1, h.2⟩
      obtain ⟨⟨r,y⟩,reply,run⟩ := Option.bind_eq_some_iff.mp run
      rw [reply]
      by_cases e : y = cube (f c.anchor) j (past ++ [r])
      · have hsub : n - past.length = j+1 := by omega
        refine ⟨k,H k,List.mem_cons_self, ?_⟩
        unfold Key.mark
        dsimp only [k]
        rw [hsub, Nat.add_sub_cancel]
        exact ⟨by omega, wrong, r,y,reply,e⟩
      · obtain ⟨x,d,hx,hm⟩ := ih (H k) (past ++ [r]) y
          (by rw [List.length_append, List.length_singleton]; omega) e run
        exact ⟨x,d,List.mem_cons_of_mem _ hx,hm⟩
    · contradiction

def Claim.program (c : Claim) (s : Stage) (n : ℕ) : Program s n :=
  if n < 256 ∧ c.proof.size = n * s.size then c.steps s n n c.anchor [] c.initial
  else .pure none

theorem Claim.program_run (c : Claim) (H : Key s n → Digest64) :
    (c.program s n).run H = c.replayWith H := by
  unfold program replayWith
  split
  · exact steps_run _ _ _ _ _ _
  · rfl

theorem Claim.program_cost (c : Claim) (s : Stage) (n : ℕ) : (c.program s n).QueryBound n := by
  unfold program
  split
  · apply steps_cost
  · exact OracleComp.queryBound_pure _ _

end Cryptix.CertiAkita.OuterRound
