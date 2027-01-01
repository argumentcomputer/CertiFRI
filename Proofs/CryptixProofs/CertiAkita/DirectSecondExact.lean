import Cryptix.CertiAkita.DirectSecond
import CryptixProofs.CertiAkita.DirectReductionExact
import CryptixProofs.CertiAkita.QuadShellValid

/-!
# Exact endpoint of the two direct p275 folds

The second transcript can only start with the first replay's result.
The height check here covers honest five-nibble encodings. It does
not turn the extraction or matrix events into probability bounds.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Second

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)

open QuadField (F E)
open QuadProduct (encodeRow)
open Reduction (Pending Claims RangeContext version draw? productDraw productRounds sumSize)
open Reduction.Projection (grid eqTable powers scalar rotate rowDot sum scale)

theorem geometry (a : Profile) :
    blocks a * 1024 * 1024 = 2^Reduction.axes a ∧
    32*4*blocks a*256 = a.capacity ∧
    mainCount a % 4 = 0 ∧ mainCount a/4+73728 ≤ 2^Second.variables a ∧
    active a ≤ 2^(Second.variables a+2) ∧
    256*1024*2^(Second.variables a+2-18) = 2^(Second.variables a+2) ∧
    32*4*2^(Second.variables a+2-18)*256 ≤ a.capacity := by
  cases a <;> decide +kernel

theorem schedule (a : Profile) :
    (blocks a = 128 ∧ Second.variables a = 22 ∧ active a = 11608064 ∧ proofBytes a = 11228 ∧
      Reduction.proofBytes a + proofBytes a = 23848) ∨
    (blocks a = 256 ∧ Second.variables a = 23 ∧ active a = 17899520 ∧ proofBytes a = 11692 ∧
      Reduction.proofBytes a + proofBytes a = 24776) := by
  cases a <;> decide +kernel

theorem signed_lane (h : Header) (i : Nat) : QuadShell.Valid (lane (seed h) i) :=
  QuadShell.draw_valid _

/-- One summand per selected coefficient of each block. -/
theorem honest_height (a : Profile) (term : Fin (blocks a) → Fin 64 → ℤ)
    (digit : ∀ b i, |term b i| ≤ 8) :
    |∑ b, ∑ i, term b i| ≤ (blocks a : ℤ)*64*8 := by
  calc
    _ ≤ ∑ b, |∑ i, term b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (blocks a), ∑ _ : Fin 64, (8:ℤ) := by
      refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => digit b i
    _ = _ := by simp [mul_assoc]

theorem five_limbs (a : Profile) (x : ℤ)
    (bound : |x| ≤ (blocks a : ℤ)*64*8) :
    ∃ d₀ d₁ d₂ d₃ d₄ : ℤ, -8 ≤ d₀ ∧ d₀ ≤ 7 ∧ -8 ≤ d₁ ∧ d₁ ≤ 7 ∧
      -8 ≤ d₂ ∧ d₂ ≤ 7 ∧ -8 ≤ d₃ ∧ d₃ ≤ 7 ∧ -8 ≤ d₄ ∧ d₄ ≤ 7 ∧
      x = d₀+16*(d₁+16*(d₂+16*(d₃+16*d₄))) := by
  have cap : (blocks a : ℤ)*64*8 ≤ 131072 := by cases a <;> decide +kernel
  have := abs_le.mp (bound.trans cap)
  let b := (x+8)/16
  let c := (b+8)/16
  let d := (c+8)/16
  refine ⟨(x+8)%16-8,(b+8)%16-8,(c+8)%16-8,(d+8)%16-8,(d+8)/16,?_⟩
  dsimp [b,c,d]
  omega

theorem header_exact {a : Profile} {prev : Pending} {op raw : ByteArray} {h : Header}
    (ok : header? a prev op raw = some h) :
    prev.point.length = Reduction.axes a ∧ h.a = a ∧ h.previous = prev ∧
    op = encodeRow h.opening ∧ h.rangeContext.bytes = raw ∧ raw.size = headerBytes a := by
  obtain ⟨_,shapeOk,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,opening,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,matchOk,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  unfold guard at shapeOk matchOk
  split at shapeOk
  · next a =>
    split at matchOk
    · next b => exact ⟨a.1,rfl,rfl,(image_iff ..).mp opening,b,a.2⟩
    · cases matchOk
  · cases shapeOk

def ProductEquation (setup : Array F) (h : Header) (claims : Claims)
    (sc prod : ByteArray) (point : List E) (value : E) : Prop :=
  let prior := framed (h.prior ++ [h.rangeContext.bytes,sc,le 8 (Reduction.axes h.a)])
  let n := Second.variables h.a+2
  point.length = n ∧ prod.size = productBytes h.a ∧
  prod.extract (4+68*n) (4+68*n+32) = QuadField.encode value ∧
  ∃ alpha,
    let pub := publicData h claims setup alpha
    productDraw prior 0 ⟨[],0⟩ 0 0 true (prod.extract 0 4) = some alpha ∧
    productRounds prior prod alpha n 4 ⟨[],target pub⟩ =
      some ⟨point,evaluate pub point * value⟩

theorem endpoint_exact {setup : Array F} {h : Header} {claims : Claims}
    {sc prod : ByteArray} {point : List E} {value : E}
    (ok : endpoint? setup h claims sc prod = some (point,value)) :
    ProductEquation setup h claims sc prod point value := by
  obtain ⟨_,sizes,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨alpha,draw,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,rounds,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,check,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
  unfold guard at sizes check
  split at sizes
  · next valid =>
    split at check
    · next eq =>
      refine ⟨eq.1,valid.2.2.2,(QuadField.read_iff ..).mp read,alpha,draw,?_⟩
      rw [← eq.2]
      exact rounds
    · cases check
  · cases sizes

def Record (a : Profile) (prev : Pending) (proof : ByteArray) (p : Pending) :=
  let i := 256+headerBytes a
  let j := i+sumSize (Second.variables a)
  let sc := proof.extract i j
  proof.size = proofBytes a ∧ prev.point.length = Reduction.axes a ∧
  p.point.length = Second.variables a+2 ∧
  ∃ (h : Header) (claims : Claims) (setup : Array F),
    h.a = a ∧ h.previous = prev ∧ proof.extract 0 256 = encodeRow h.opening ∧
    h.rangeContext.bytes = proof.extract 256 i ∧ h.next = p.cm ∧
    QuadSetup.Receipt a.capacity setup ∧
    Reduction.RangeEquations h.rangeContext sc claims ∧
    ProductEquation setup h claims sc (proof.extract j proof.size) p.point p.value ∧
    p.session = nextSession h proof p.point p.value

theorem replay_exact {a : Profile} {prev p : Pending} {proof : ByteArray}
    (ok : replay? a prev proof = some p) : Record a prev proof p := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨h,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,range,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨setup,derived,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨xs,y⟩,prod,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  obtain ⟨valid,ha,hprev,opening,header,_⟩ := header_exact read
  have finish := endpoint_exact prod
  have len : xs.length = Second.variables h.a+2 := finish.1
  rw [ha] at len
  unfold guard at pass
  split at pass
  · next fit =>
    exact ⟨fit,valid,len,h,c,setup,ha,hprev,opening,header,rfl,QuadSetup.derive_receipt derived,
      Reduction.range_exact range,finish,rfl⟩
  · cases pass

theorem checkEnv_exact {front : Front} {x : Input} {cm arithmetic first second : ByteArray}
    {vk expected stmt wire : ByteArray} {p : Pending}
    (bound : leaf? vk expected stmt wire = some x.binding)
    (ok : derivePending? front x cm arithmetic first second = some p) :
    stmt.size = 197 ∧ x.binding.vkAuth.toBytes = vk ∧
    x.binding.statement = Cryptix.B2M16.root stmt ∧ expected = x.binding.statement.toBytes ∧
    wire = leafWire x.binding.statement ∧ wire.size = 160 ∧
    x.binding.claims = hashWithPersonal claimTag wire ∧
    256+x.profile.heights+x.arithmeticSize+first.size+second.size < 100000 ∧
    ∃ (f : Image) (q : OpeningRequestV1) (prev : Pending),
      cm = encodeRow f ∧ arithmetic.size = x.arithmeticSize ∧
      front x arithmetic (root x f) = some q ∧
      Reduction.Record x f q first prev ∧ Record x.profile prev second p := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨prev,step,finish⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sz,key,digest,pin,claims,len,tag,f,q,bytes,count,actual,record⟩ :=
    Reduction.checkEnv_exact bound step
  unfold guard at pass
  split at pass
  · next cap =>
    exact ⟨sz,key,digest,pin,claims,len,tag,cap,f,q,prev,bytes,count,actual,record,replay_exact finish⟩
  · cases pass

end Cryptix.CertiAkita.Direct.Second
