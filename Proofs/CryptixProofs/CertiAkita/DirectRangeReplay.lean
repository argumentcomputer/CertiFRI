import CryptixProofs.CertiAkita.DirectRangeProgram

/-!
# Agreement with direct byte replay

This includes the exact BLAKE2b input bytes, the work test, and all
early exits. The header is supplied by one of the two direct readers.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadField (p F K L E scalar model)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)
open LinkDigest (Space blake)
open Reduction (RangeContext Stage Cursor Phase Claims)
open scoped Classical

open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (rangePoint sumDraw sumRounds stage? reduce? sumSize span stride
  weight mix applyGate values? update)
open OracleReplay (trace trace_bind)
open TraceLine (Hash)

variable {s : Shape} {h : RangeContext} {raw : ByteArray}

theorem ask_blake {α : Type} (q : Query) (k : E → Program α)
    (ready : Ready s q.h) (ok : q.draw.Fits s.n) :
    (ask s q k).run blake =
      (Reduction.draw? q.draw.tag (q.h.prior ++ q.draw.parts q.h) q.nonce).bind
        (fun x => (k x).run blake) := by
  by_cases len : q.nonce.size = 4
  · have live : q.Live s := ⟨ready,len,ok⟩
    rw [ask,dite_eq_left live,OracleComp.run_queryBind]
    have actual : Reduction.draw? q.draw.tag (q.h.prior ++ q.draw.parts q.h) q.nonce =
        QuadDraw.draw? (blake (addr s q live)) := by
      rw [Reduction.draw?,guard,ite_eq_left len]
      rfl
    rw [actual]
    cases QuadDraw.draw? (blake (addr s q live)) <;> rfl
  · have no : ¬q.Live s := fun z => len z.2.1
    rw [ask,dite_eq_right no,Reduction.draw?,guard,ite_eq_right len]
    rfl

theorem point_blake (ready : Ready s h) (n : Nat) (xs : List E)
    (len : xs.length+n = s.n) :
    (collect s h n xs).run blake = rangePoint h n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [collect,ask_blake (probe h xs) _ ready (show xs.length < s.n by omega),rangePoint]
    simp only [Option.bind_eq_bind,probe,Draw.tag,Draw.parts]
    congr 1
    funext x
    exact ih _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)

theorem counted {bs : ByteArray} {n off : Nat} {xs : List E}
    (ok : readPoints bs n off = some xs) : xs.length = n := by
  induction n generalizing off xs with
  | zero => cases ok;rfl
  | succ n ih =>
    rw [readPoints] at ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,tail,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj last
    rw [List.length_cons,ih tail]

theorem ask_message {α : Type} (a : Stage) (off : Nat) (b : E) (c : Cursor)
    (ts : List E) (k : E → Program α) (ready : Ready s h) (bound : raw.size ≤ 10520)
    (len : a.target.length = s.n) (left : c.point.length < s.n)
    (count : ts.length = 0 ∨ ts.length = a.phase.degree) :
    (ask s (message h raw off a b c ts) k).run blake =
      (sumDraw h raw off a b c ts).bind (fun x => (k x).run blake) := by
  have bytes : (raw.extract 0 off).size ≤ 10520 := by rw [ByteArray.size_extract];omega
  exact ask_blake _ _ ready (show (Draw.sum (raw.extract 0 off) a b c ts).Fits s.n from
    ⟨bytes,len,left,count⟩)

theorem steps_blake (ready : Ready s h) (bound : raw.size ≤ 10520) (a : Stage) (b : E)
    (len : a.target.length = s.n) (n off : Nat) (c : Cursor) (fit : c.point.length+n = s.n) :
    (steps s h raw a b n off c).run blake = sumRounds h raw a b n off c := by
  induction n generalizing c off with
  | zero => rfl
  | succ n ih =>
    rw [steps,sumRounds]
    cases low : QuadField.read? raw off with
    | none => rfl
    | some v =>
      cases high : readPoints raw (a.phase.degree-1) (off+32) with
      | none => rfl
      | some hi =>
        have count : (v::hi).length = a.phase.degree := by
          rw [List.length_cons,counted high]
          cases a.phase <;> rfl
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [ask_message _ _ _ _ _ _ ready bound len (by omega) (.inr count)]
        congr 1
        funext r
        exact ih _ _ (by simp only [advance,List.length_append,List.length_cons,List.length_nil];omega)

theorem stage_blake (ready : Ready s h) (bound : raw.size ≤ 10520) (a : Stage) (off : Nat)
    (len : a.target.length = s.n) :
    (stage s h raw off a).run blake = stage? h raw off a := by
  rw [stage,ask_message a off 0 ⟨[],0⟩ [] _ ready bound len s.fits.2.2.1 (.inl rfl),stage?]
  simp only [Option.bind_eq_bind,ready.1]
  congr 1
  funext b
  rw [run_next,steps_blake ready bound a b len _ _ _ (by simp [beginAt])]
  rfl

theorem reduce_blake (ready : Ready s h) (raw : ByteArray) :
    (run s h raw).run blake = reduce? h raw := by
  unfold run reduce?
  rw [ready.1]
  by_cases fit : raw.size = sumSize s.n
  · have bound := fit.trans_le s.fits.2.2.2.2.2.2
    simp only [ready,fit,and_self,ite_true,guard,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,run_next,point_blake ready s.n [] (Nat.zero_add _)]
    cases draw : rangePoint h s.n [] with
    | none => rfl
    | some tau =>
      have size : tau.length = s.n := (Reduction.point_length draw).trans (Nat.zero_add _)
      simp only [Option.bind_some,stage_blake ready bound ⟨.range,tau,fun _ => 0⟩ 0 size]
      cases step : stage? h raw 0 ⟨.range,tau,fun _ => 0⟩ with
      | none => simp only [Option.bind_none]
      | some first =>
        have nextSize : first.point.length = s.n := (Reduction.stage_exact step).1.trans ready.1
        simp only [Option.bind_some]
        exact stage_blake ready bound ⟨.square,first.point,first.values⟩ (span .range s.n) nextSize
  · rw [ite_eq_right (fun z => fit z.2),guard,ite_eq_right fit]
    rfl

end Cryptix.CertiAkita.Direct.DigitCheck
