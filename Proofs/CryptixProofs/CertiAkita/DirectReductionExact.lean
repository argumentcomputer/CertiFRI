import CryptixProofs.CertiAkita.DirectRangeExact
import CryptixProofs.CertiAkita.QuadSetup

/-!
# What the executable proves about a pending direct opening

The receipt includes the exact arithmetic callback, setup selection,
both range equations, the product endpoint and the remaining opening.
No external target, opening point or public weight is assumed.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Reduction

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)


open QuadField (F E)
open QuadProduct (encodeRow)

def ProductEquation (setup : Array F) (h : Header) (claims : Claims)
    (sc prod : ByteArray) (point : List E) (value : E) : Prop :=
  let a := h.x.profile
  let prior := framed (h.prior ++ [h.bytes,sc,le 8 a.nv])
  point.length = axes a ∧ prod.size = productBytes a ∧
  prod.extract (4+68*axes a) (4+68*axes a+32) = QuadField.encode value ∧
  ∃ alpha,
    let pub := Projection.publicData h claims setup alpha
    productDraw prior 0 ⟨[],0⟩ 0 0 true (prod.extract 0 4) = some alpha ∧
    productRounds prior prod alpha (axes a) 4 ⟨[],Projection.target pub⟩ =
      some ⟨point,Projection.evaluate pub point * value⟩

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

/-- The exact slices are tied to the same request in every hash. -/
def Record (x : Input) (cm : Image) (q : OpeningRequestV1) (proof : ByteArray) (p : Pending) :=
  let i := 256+headerBytes x.profile
  let j := i+sumBytes x.profile
  let sc := proof.extract i j
  fits x proof ∧ Valid x cm q ∧ p.point.length = axes x.profile ∧
  ∃ (h : Header) (claims : Claims) (setup : Array F),
    h.x = x ∧ h.cm = cm ∧ h.q = q ∧ proof.extract 0 256 = encodeRow h.opening ∧
    h.bytes = proof.extract 256 i ∧ h.next = p.cm ∧
    QuadSetup.Receipt x.profile.capacity setup ∧
    RangeEquations h.rangeContext sc claims ∧
    ProductEquation setup h claims sc (proof.extract j proof.size) p.point p.value ∧
    p.session = nextSession h proof p.point p.value

theorem replay_exact {x : Input} {cm : Image} {q : OpeningRequestV1} {proof : ByteArray}
    {p : Pending} (ok : replay? x cm q proof = some p) : Record x cm q proof p := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨h,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,range,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨setup,derived,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨xs,y⟩,prod,last⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj last
  obtain ⟨valid,hx,hcm,hq,opening,header,_⟩ := header_exact read
  have finish := endpoint_exact prod
  have len : xs.length = axes h.x.profile := finish.1
  rw [hx] at len
  unfold guard at pass
  split at pass
  · next fit =>
    exact ⟨fit,valid,len,h,c,setup,hx,hcm,hq,opening,header,rfl,QuadSetup.derive_receipt derived,
      range_exact range,finish,rfl⟩
  · cases pass

theorem derived_exact {front : Front} {x : Input} {cm arithmetic proof : ByteArray}
    {p : Pending} (ok : derivePending? front x cm arithmetic proof = some p) :
    ∃ (f : Image) (q : OpeningRequestV1),
      cm = encodeRow f ∧ arithmetic.size = x.arithmeticSize ∧
      front x arithmetic (root x f) = some q ∧ Record x f q proof p := by
  obtain ⟨q,actual,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,read,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f',other,bytes,frontOk,_⟩ := derive_iff.mp actual
  have unique := (image_iff cm f').mpr other
  rw [read] at unique
  obtain rfl := Option.some.inj unique
  exact ⟨f,q,other,bytes,frontOk,replay_exact run⟩

theorem checkEnv_exact {front : Front} {x : Input} {cm arithmetic proof : ByteArray}
    {vk expected stmt wire : ByteArray} {p : Pending}
    (bound : leaf? vk expected stmt wire = some x.binding)
    (ok : derivePending? front x cm arithmetic proof = some p) :
    stmt.size = 197 ∧ x.binding.vkAuth.toBytes = vk ∧
    x.binding.statement = Cryptix.B2M16.root stmt ∧ expected = x.binding.statement.toBytes ∧
    wire = leafWire x.binding.statement ∧ wire.size = 160 ∧
    x.binding.claims = hashWithPersonal claimTag wire ∧
    ∃ (f : Image) (q : OpeningRequestV1),
      cm = encodeRow f ∧ arithmetic.size = x.arithmeticSize ∧
      front x arithmetic (root x f) = some q ∧ Record x f q proof p := by
  obtain ⟨_,sz,key,digest,pin,claims,len,tag⟩ := leaf_exact bound
  exact ⟨sz,key,digest,pin,claims,len,tag,derived_exact ok⟩

end Cryptix.CertiAkita.Direct.Reduction
