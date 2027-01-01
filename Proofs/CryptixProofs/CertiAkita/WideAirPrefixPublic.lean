import CryptixProofs.CertiAkita.WideAirPrefixComplete
import CryptixProofs.CertiAkita.WideBalance

/-!
# Refine the signed public rational sum at the actual two draws

The public sum skips entries of zero multiplicity. Every denominator
used for a nonzero entry is checked before inversion. The wide memory
bus moves this public sum to the other side by negating the signed
multiplicities, leaving the fingerprint polynomials unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Ext5Air (macroRowOfArray)
open Cryptix.CertiWHIR.Blake2b512Air (shiftInOfArray)
open WideAir (Public Shape Obligations prepareWith)
open Gkr (E State Values Reads Rounds)
open Cryptix.CertiFRI.Stark.Model (fpPoly)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (ext5_toModel_add ext5_toModel_sub
  ext5_toModel_mul ext5_toModel_zero ext5_toModel_neg toModel_ext5OfNat
  toModel_injective busFingerprint_toModel_eq_fpPoly)
open WideBalance (Bus rational)

def item (e : SignedPubEntry) : Fp5Model × List Fp5Model :=
  (e.mult,(e.tag : Fp5Model) :: e.vals.map GoldilocksExt5.toModel)

def positive (es : Array SignedPubEntry) : Bus Fp5Model := es.toList.map item

def negative (es : Array SignedPubEntry) : Bus Fp5Model :=
  (positive es).map fun it => (-it.1,it.2)

def denominator (α β : E) (e : SignedPubEntry) :=
  α.toModel - (fpPoly (item e).2).eval β.toModel

theorem signed_cast (m : Int) : (ext5OfInt m).toModel = (m : Fp5Model) := by
  unfold ext5OfInt
  split
  · rename_i h
    rw [toModel_ext5OfNat,←Int.cast_natCast,Int.toNat_of_nonneg h]
  · rename_i h
    rw [ext5_toModel_neg,toModel_ext5OfNat,←Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : 0 ≤ -m),Int.cast_neg,neg_neg]

def divisor (α β : E) (e : SignedPubEntry) :=
  α.sub (Cryptix.CertiWHIR.Ext5Air.busFingerprint β e.tag e.vals)

theorem divisor_eq (α β : E) (e : SignedPubEntry) :
    (divisor α β e).toModel = denominator α β e := by
  rw [divisor,ext5_toModel_sub,busFingerprint_toModel_eq_fpPoly]
  rfl

def accumulate (α β : E) (e : SignedPubEntry) (acc : E) : Option (ForInStep E) := do
  if e.mult != 0 then
    let d := divisor α β e
    if d == GoldilocksExt5.zero then failure
    pure (.yield (acc.add ((ext5OfInt e.mult).mul d.inv)))
  else pure (.yield acc)

theorem contribution (α β : E) (e : SignedPubEntry) (acc : E) :
    (acc.add ((ext5OfInt e.mult).mul (divisor α β e).inv)).toModel =
      acc.toModel + (item e).1 / denominator α β e := by
  rw [ext5_toModel_add,ext5_toModel_mul,signed_cast,div_eq_mul_inv]
  have inv : (divisor α β e).inv.toModel = (denominator α β e)⁻¹ :=
    (GoldilocksExt5.toModel_inv _).trans (congrArg Inv.inv (divisor_eq α β e))
  rw [inv]
  rfl

variable {α β : E}

theorem accumulated {e : SignedPubEntry} {a : E} {next : ForInStep E}
    (ok : accumulate α β e a = some next) :
    ∃ v, next = .yield v ∧
      v.toModel = a.toModel + (item e).1 / denominator α β e ∧
      (e.mult ≠ 0 → denominator α β e ≠ 0) := by
  unfold accumulate at ok
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok
    · rename_i nz
      refine ⟨_,(Option.some.inj ok).symm,contribution α β e a,?_⟩
      intro _ zero
      apply nz
      apply beq_iff_eq.mpr
      apply toModel_injective
      exact (divisor_eq α β e).trans (zero.trans ext5_toModel_zero.symm)
  · rename_i skip
    have no : e.mult = 0 := by
      by_contra ne
      exact skip (bne_iff_ne.mpr ne)
    exact ⟨a,(Option.some.inj ok).symm,by simp only [item,no,Int.cast_zero,zero_div,add_zero],
      fun ne => (ne no).elim⟩

theorem sum {es : List SignedPubEntry} {a r : E}
    (ok : forIn (m := Option) es a (accumulate α β) = some r) :
    r.toModel = a.toModel + rational (es.map item) α.toModel β.toModel ∧
      ∀ e ∈ es, e.mult ≠ 0 → denominator α β e ≠ 0 := by
  induction es generalizing a with
  | nil =>
    rw [List.forIn_nil] at ok
    obtain rfl := Option.some.inj ok
    simp [rational]
  | cons e es ih =>
    rw [List.forIn_cons] at ok
    rcases Option.bind_eq_some_iff.mp ok with ⟨next,step,rest⟩
    obtain ⟨v,rfl,add,nonzero⟩ := accumulated step
    obtain ⟨value,safe⟩ := ih (a := v) rest
    constructor
    · rw [value,add,add_assoc]
      simp only [rational,List.map_cons,List.sum_cons,denominator]
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact nonzero
      · exact safe x tail

variable {es : Array SignedPubEntry} {r : E}

theorem public_check (ok : computeSignedPubRat α β es = some r) :
    r.toModel = rational (positive es) α.toModel β.toModel ∧
      ∀ e ∈ es.toList, e.mult ≠ 0 → denominator α β e ≠ 0 := by
  unfold computeSignedPubRat at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨v,loops,done⟩
  have eq : v = r := Option.some.inj done
  subst v
  have h : forIn (m := Option) es.toList GoldilocksExt5.zero (accumulate α β) = some r := by
    rw [Array.forIn_toList]
    exact loops
  obtain ⟨value,safe⟩ := sum h
  rw [ext5_toModel_zero,zero_add] at value
  exact ⟨value,safe⟩

theorem public_rat (ok : computeSignedPubRat α β es = some r) :
    r.toModel = rational (positive es) α.toModel β.toModel :=
  (public_check ok).1

private theorem negate (xs : Bus Fp5Model) (a b : Fp5Model) :
    rational (xs.map fun it => (-it.1,it.2)) a b = -rational xs a b := by
  induction xs with
  | nil => simp [rational]
  | cons x xs ih =>
    simp only [rational,List.map_cons,List.sum_cons,neg_div] at ih ⊢
    rw [ih]
    abel

theorem negative_rat (es : Array SignedPubEntry) (a b : Fp5Model) :
    rational (negative es) a b = -rational (positive es) a b :=
  negate _ _ _

theorem append_rat (xs ys : Bus Fp5Model) (a b : Fp5Model) :
    rational (xs ++ ys) a b = rational xs a b + rational ys a b := by
  simp only [rational,List.map_append,List.sum_append]

variable {H : WhirHashOracle} {x : Public} {ctx air : ByteArray}
    {s : Shape} {out : OuterAirTransparentResult} {t : Trace}

theorem Linked.public_rat (h : Linked H x ctx air s out t) :
    t.rat.toModel = rational (positive (WideAir.entries x)) t.alpha.toModel t.beta.toModel :=
  (public_check h.signed).1

theorem Linked.public_nonzero (h : Linked H x ctx air s out t) :
    ∀ e ∈ (WideAir.entries x).toList, e.mult ≠ 0 → denominator t.alpha t.beta e ≠ 0 :=
  (public_check h.signed).2

theorem Linked.zero_iff (h : Linked H x ctx air s out t) (xs : Bus Fp5Model) :
    rational (xs ++ negative (WideAir.entries x)) t.alpha.toModel t.beta.toModel = 0 ↔
      rational xs t.alpha.toModel t.beta.toModel = t.rat.toModel := by
  rw [append_rat,negative_rat,←h.public_rat,←sub_eq_add_neg,sub_eq_zero]

private theorem permuted {K : Type} [Field K] {xs ys : Bus K} (order : xs.Perm ys) (a b : K) :
    rational xs a b = rational ys a b := by
  unfold rational
  apply List.Perm.sum_eq
  exact order.map _

theorem Linked.perm_zero_iff (h : Linked H x ctx air s out t) {all xs : Bus Fp5Model}
    (order : all.Perm (xs ++ negative (WideAir.entries x))) :
    rational all t.alpha.toModel t.beta.toModel = 0 ↔
      rational xs t.alpha.toModel t.beta.toModel = t.rat.toModel := by
  rw [permuted order,h.zero_iff]

end Cryptix.CertiAkita.WideAirPrefix
