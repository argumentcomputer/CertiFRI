import CryptixProofs.CertiAkita.DirectTraceLive

/-!
# Completeness of the compressed line message

Build a message from the genuine restriction of the committed array.
Only its linear coefficient is omitted. The two endpoints recover
that coefficient even for a base-field input point.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

open Polynomial (coeff_X_mul coeff_X_mul_zero coeff_C coeff_add coeff_eq_zero_of_natDegree_lt)

def words (f : Polynomial L) (start count : ℕ) :=
  (List.range' start count).map fun i => QuadField.equiv.symm (f.coeff i)

theorem words_length (f : Polynomial L) (s n : ℕ) : (words f s n).length = n := by
  simp [words]

theorem words_coeff (f : Polynomial L) (s n i : ℕ) (hi : i < n) :
    (tailPoly (words f s n)).coeff i = f.coeff (s+i) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    rw [words,List.range'_succ,List.map_cons,tailPoly,coeff_add]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,add_zero,Nat.add_zero,coeff_C,ite_eq_left rfl]
      exact QuadField.equiv.apply_symm_apply _
    | succ j =>
      rw [coeff_X_mul,coeff_C,ite_eq_right (by omega),zero_add,← words,
        ih (s+1) j (by omega),show s+1+j = s+(j+1) by omega]

def message (r : Split) (v : Array F) (nonce : ByteArray) : Message :=
  let f := honest r v
  ⟨QuadField.equiv.symm (f.coeff 0),words f 2 r.rest.length,nonce⟩

theorem message_eq {r : Split} {v : Array F} {p : Pending}
    (low : r.lo.length = 8) (pt : r.whole = p.point) (ok : Original v p) (nonce : ByteArray) :
    sent (message r v nonce) p.value = honest r v := by
  let f := honest r v
  let g := sent (message r v nonce) p.value
  have ce : g.coeff 0 = f.coeff 0 := by
    unfold g
    rw [sent,coeff_add,coeff_X_mul_zero,add_zero,coeff_C,ite_eq_left rfl]
    exact QuadField.equiv.apply_symm_apply _
  have high (i : ℕ) : g.coeff (i+1+1) = f.coeff (i+1+1) := by
    by_cases live : i < r.rest.length
    · unfold g
      rw [sent,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul,coeff_add,
        coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul]
      exact (words_coeff f 2 r.rest.length i live).trans
        (congrArg f.coeff (by omega : 2+i = i+1+1))
    · have df := honest_degree r v
      have dg := sent_degree (message r v nonce) p.value
      have len : (message r v nonce).high.length = r.rest.length := words_length ..
      have bd : g.natDegree < i+1+1 := lt_of_le_of_lt dg (by omega)
      have bd' : f.natDegree < i+1+1 := lt_of_le_of_lt df (by omega)
      rw [coeff_eq_zero_of_natDegree_lt bd,coeff_eq_zero_of_natDegree_lt bd']
  have swap : g + X * C (f.coeff 1) = f + X * C (g.coeff 1) := by
    ext i : 2
    rw [coeff_add,coeff_add]
    match i with
    | 0 => rw [ce,coeff_X_mul_zero,coeff_X_mul_zero]
    | 1 => rw [coeff_X_mul,coeff_X_mul,coeff_C,coeff_C,ite_eq_left rfl,ite_eq_left rfl,add_comm]
    | i+2 => rw [high,coeff_X_mul,coeff_X_mul,coeff_C,coeff_C,ite_eq_right (by omega),
        ite_eq_right (by omega)]
  have ez : g.eval 0 = f.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,← Polynomial.coeff_zero_eq_eval_zero,ce]
  have endg : g.eval 0 + star (g.eval 1) = model p.value := sent_endpoints ..
  have endf : f.eval 0 + star (f.eval 1) = model p.value := by
    rw [show f = honest r v from rfl,endpoints r low,pt]
    exact ok.symm
  rw [ez,← endf] at endg
  have eo := star_injective (add_left_cancel endg)
  have ev := congrArg (Polynomial.eval 1) swap
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    one_mul,eo] at ev
  rw [add_left_cancel ev] at swap
  exact add_right_cancel swap

theorem read_bytes (a : Profile) (m : Message) (len : m.high.length = Second.variables a)
    (nonce : m.nonce.size = 4) : read? a m.bytes = some m := by
  have cap : m.bytes.size = size a := by
    rw [Message.bytes,ByteArray.size_append,ByteArray.size_append,QuadField.encode_size,
      fields_size,len,nonce,size,degree]
    omega
  have first : QuadField.read? m.bytes 0 = some m.c₀ := by
    rw [QuadField.read_iff,Message.bytes,ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_left (QuadField.encode_size _).symm
  have tail : readPoints m.bytes (Second.variables a) 32 = some m.high := by
    rw [← len]
    apply readPoints_at
    exact middle _ _ _ (QuadField.encode_size _).symm (by rw [QuadField.encode_size,fields_size])
  have last : m.bytes.extract (size a-4) (size a) = m.nonce := by
    unfold Message.bytes
    apply ByteArray.extract_append_eq_right
    · rw [ByteArray.size_append,QuadField.encode_size,fields_size,len,size,degree]
      omega
    · rw [← ByteArray.size_append]
      exact cap.symm
  cases m
  simp only [read?,guard,cap,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,first,
    tail,last,len,nonce,and_self]


/-- An honest array yields a checked packed evaluation for every
four-byte nonce whose public draw succeeds and selector is nonzero. -/
theorem complete {a : Profile} {prev : Pending} {r : Split} {v : Array F}
    (cut : split? a prev = some r) (ok : Original v prev)
    (nonce : ByteArray) (width : nonce.size = 4)
    (t : E) (draw : QuadDraw.draw? (hashWithPersonal tag
      (payload prev (message r v nonce).bytes)) = some t)
    (live : (mix (weights r.x r.y) t).low ≠ 0 ∨ (mix (weights r.x r.y) t).high ≠ 0) :
    ∃ c, replay? a prev (message r v nonce).bytes = some c ∧ Correct v c := by
  obtain ⟨lo,pt,len⟩ := split_exact cut
  let m := message r v nonce
  have high : m.high.length = Second.variables a := (words_length ..).trans len
  let z : Ticket := ⟨a,prev,m.bytes,r,m,cut,read_bytes a m high width⟩
  have eq : sent z.m z.prev.value = honest z.r v := message_eq lo pt ok nonce
  obtain ⟨c,pass,valid⟩ := honest_finish (z := z) eq draw live
  exact ⟨c,z.concrete.symm.trans pass,valid⟩

end Cryptix.CertiAkita.Direct.TraceLine
