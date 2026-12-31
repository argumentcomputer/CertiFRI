import Cryptix.CertiAkita.OuterChain
import Cryptix.CertiAkita.OuterLogUp

/-!
# Transparent GKR reduction for the quadratic-field LogUp tree

The caller supplies the expected public inputs, bus challenges, leaf
depth and an anchor binding the outer statement and trace commitment.
The proof contains one denominator followed by each layer's sum-check
messages and child values. The schedule is derived from the depth.

Successful replay returns the next transcript link, leaf evaluation
point and two claims for the AIR. Their authentication is external.
-/

namespace Cryptix.CertiAkita.OuterGkr

open Fp128 OuterLogUp Cryptix.CertiBlake2b

def rootDomain := "Ix-Akita-Q2-GR01".toUTF8
def mixDomain := "Ix-Akita-Q2-GM01".toUTF8
def lowDomain := "Ix-Akita-Q2-GF01".toUTF8
def highDomain := "Ix-Akita-Q2-GF02".toUTF8

theorem domains :
    let ds := [rootDomain,mixDomain,lowDomain,highDomain,OuterRound.personal]
    ds.Nodup ∧ ∀ d ∈ ds, d.size = 16 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · decide +kernel
  · intro d h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Draw a single unreduced challenge from the first two 128-bit
slots. The sum-check messages have their own work check in OuterChain. -/
def draw? (digest : Digest64) : Option Ext :=
  let w := Qrom.unpack digest
  if hx : w.1.val < q then
    if hy : w.2.1.val < q then some ⟨⟨_,hx⟩,⟨_,hy⟩⟩ else none
  else none

theorem draw_iff (d : Digest64) (r : Ext) :
    draw? d = some r ↔ (Qrom.unpack d).1.val = r.re.val ∧
      (Qrom.unpack d).2.1.val = r.im.val := by
  unfold draw?
  dsimp only
  split
  · split
    · constructor
      · intro h; cases h; exact ⟨rfl,rfl⟩
      · intro h; exact congrArg some (Ext.ext (Fin.ext h.1) (Fin.ext h.2))
    · simp; omega
  · simp; omega

structure Context where
  anchor : Digest64
  alpha : Ext
  beta : Ext
  publicEntries : List Entry

structure State where
  link : Digest64
  point : List Ext
  node : Node
  deriving DecidableEq, BEq

inductive Fan where
  | two | four
  deriving DecidableEq, BEq, Repr

def Fan.bits : Fan → Nat
  | .two => 1
  | .four => 2

def Fan.stage : Fan → OuterRound.Stage
  | .two => .gkr2
  | .four => .gkr4

def Fan.words (f : Fan) := 2 * 2^f.bits
def Fan.size (f : Fan) (n : Nat) := n * f.stage.size + f.words * 32

/-- With odd depth the first layer consumes one bit. The remaining
layers each consume two. The root occupies the first 32 bytes. -/
def byteSize : Nat → Nat
  | 0 => 32
  | 1 => 32 + Fan.two.size 0
  | d+2 => byteSize d + Fan.four.size d

/-- A layer sends all numerators first, followed by all denominators. -/
inductive Children where
  | two (a b : Node)
  | four (a b c d : Node)
  deriving DecidableEq, Repr

def Children.fan : Children → Fan
  | .two .. => .two
  | .four .. => .four

def Children.values : Children → List Ext
  | .two a b => [a.num,b.num,a.den,b.den]
  | .four a b c d => [a.num,b.num,c.num,d.num,a.den,b.den,c.den,d.den]

def Children.encode (c : Children) := Ext.encodeList c.values

def Children.parse? : Fan → List Ext → Option Children
  | .two, [a,b,c,d] => some (.two ⟨a,c⟩ ⟨b,d⟩)
  | .four, [a,b,c,d,e,f,g,h] => some (.four ⟨a,e⟩ ⟨b,f⟩ ⟨c,g⟩ ⟨d,h⟩)
  | _, _ => none

@[simp] theorem Children.size (c : Children) : c.encode.size = c.fan.words * 32 := by
  rw [encode, Ext.encodeList_size]
  cases c <;> rfl

theorem Children.parse_iff (fan : Fan) (xs : List Ext) (c : Children) :
    parse? fan xs = some c ↔ c.fan = fan ∧ xs = c.values := by
  constructor
  · intro h
    unfold parse? at h
    split at h <;> cases h <;> exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    cases c <;> rfl

def Children.gate (lam : Ext) : Children → Ext
  | .two a b => gate2 a b lam
  | .four a b c d => gate4 a b c d lam

def foldPair (r : Ext) (a b : Node) : Node :=
  ⟨(1-r)*a.num + r*b.num, (1-r)*a.den + r*b.den⟩

def foldQuad (x y : Ext) (a b c d : Node) : Node :=
  foldPair y (foldPair x a b) (foldPair x c d)

/-- Equality kernel. The verifier checks the two lengths before use. -/
def equality : List Ext → List Ext → Ext
  | [], [] => 1
  | a :: as, b :: bs => ((1-a)*(1-b) + a*b) * equality as bs
  | _, _ => 0

-- Decimal, NUL-terminated integer metadata avoids truncating the
-- variable-width signed multiplicity and the bus and tuple sizes.
private def integer (n : Int) := (toString n).toUTF8.push 0

def Context.input (ctx : Context) (bits : Nat) (root : Node) : ByteArray :=
  let base := ctx.anchor.toBytes ++ le 2 bits ++ ctx.alpha.encode ++ ctx.beta.encode ++
    root.den.encode ++ root.num.encode ++ integer ctx.publicEntries.length
  ctx.publicEntries.foldl (fun buf e =>
    buf ++ integer e.mult ++ integer e.tag ++ integer e.vals.length ++ Ext.encodeList e.vals) base

/-- Start from the public rational sum and the prover's denominator.
The maximum depth is imposed by the one-byte round count in OuterChain. -/
def start? (ctx : Context) (bits : Nat) (den : Ext) : Option State :=
  if bits ≤ 257 then
    (boundary? ctx.alpha ctx.beta ctx.publicEntries den).map fun root =>
      ⟨hashWithPersonal rootDomain (ctx.input bits root), [], root⟩
  else none

def mixLink (fan : Fan) (s : State) : Digest64 :=
  hashWithPersonal mixDomain (s.link.toBytes ++ ByteArray.mk #[fan.stage.tag] ++
    s.node.num.encode ++ s.node.den.encode ++ Ext.encodeList s.point)

def lowLink (out : OuterRound.Result) (c : Children) : Digest64 :=
  hashWithPersonal lowDomain (out.link.toBytes ++ ByteArray.mk #[c.fan.stage.tag] ++
    out.value.encode ++ Ext.encodeList out.point ++ c.encode)

def highLink (lo : Digest64) : Digest64 := hashWithPersonal highDomain lo.toBytes

/-- The two low bits bind adjacent children before interpolating the
resulting pairs. All children have already entered the digest. -/
def descend? (out : OuterRound.Result) (c : Children) : Option State := do
  let lo := lowLink out c
  let x ← draw? lo
  match c with
  | .two a b => return ⟨lo, x :: out.point, foldPair x a b⟩
  | .four a b c d =>
    let hi := highLink lo
    let y ← draw? hi
    return ⟨hi, x :: y :: out.point, foldQuad x y a b c d⟩

def parseLayer? (fan : Fan) (n : Nat) (packet : ByteArray) : Option (ByteArray × Children) :=
  if packet.size = fan.size n then do
    let cut := n * fan.stage.size
    let xs ← Ext.readList? packet cut fan.words
    let c ← Children.parse? fan xs
    return (packet.extract 0 cut, c)
  else none

def claim (fan : Fan) (s : State) (lam : Ext) (proof : ByteArray) : OuterRound.Claim :=
  ⟨mixLink fan s, mix lam s.node, proof⟩

/-- Replay exactly one layer, including canonical scalar decoding and
the check at the terminal point of its sum-check. -/
def layer? (fan : Fan) (n : Nat) (s : State) (packet : ByteArray) : Option State :=
  if n < 256 ∧ s.point.length = n then do
    let (proof,c) ← parseLayer? fan n packet
    let lam ← draw? (mixLink fan s)
    let out ← (claim fan s lam proof).replay fan.stage n
    if out.point.length = n ∧ equality s.point out.point * c.gate lam = out.value then
      descend? out c
    else none
  else none

def walk? (s : State) (proof : ByteArray) : Nat → Option State
  | 0 => some s
  | 1 => layer? .two 0 s (proof.extract 32 (byteSize 1))
  | d+2 => do
    let prev ← walk? s proof d
    layer? .four d prev (proof.extract (byteSize d) (byteSize (d+2)))

/-- The count is checked before any recursion on the verifier-selected
depth. The explicit root denominator is the only leading scalar. -/
def replay? (ctx : Context) (bits : Nat) (proof : ByteArray) : Option State :=
  if bits ≤ 257 ∧ proof.size = byteSize bits then do
    let den ← Ext.read? proof 0
    let s ← start? ctx bits den
    walk? s proof bits
  else none

def verify (ctx : Context) (bits : Nat) (proof : ByteArray) (check : State → Bool) : Bool :=
  (replay? ctx bits proof).any check

theorem verify_iff (ctx : Context) (bits : Nat) (proof : ByteArray) (check : State → Bool) :
    verify ctx bits proof check = true ↔ ∃ s, replay? ctx bits proof = some s ∧ check s = true :=
  Option.any_eq_true _ _

/-- Exact separation into chain bytes and a canonical vector of child
values. The sum-check verifier checks the chain encoding separately. -/
theorem parseLayer_iff (fan : Fan) (n : Nat) (packet proof : ByteArray) (c : Children) :
    parseLayer? fan n packet = some (proof,c) ↔
      proof.size = n * fan.stage.size ∧ c.fan = fan ∧ packet = proof ++ c.encode := by
  constructor
  · intro h
    unfold parseLayer? at h
    split at h <;> try contradiction
    next sz =>
      obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨child,hchild,endp⟩ := Option.bind_eq_some_iff.mp h
      cases endp
      obtain ⟨hc,rfl⟩ := (Children.parse_iff ..).mp hchild
      have he := ((Ext.readList_iff ..).mp hxs).2
      unfold Fan.size at sz
      refine ⟨by rw [ByteArray.size_extract]; omega, hc, ?_⟩
      rw [Children.encode, ← he, ByteArray.extract_append_extract,
        Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega), ← sz,
        ByteArray.extract_zero_size]
  · rintro ⟨hs,rfl,rfl⟩
    have sz : (proof ++ c.encode).size = c.fan.size n := by
      rw [ByteArray.size_append, hs, Children.size, Fan.size]
    have vals : Ext.readList? (proof ++ c.encode) (n*c.fan.stage.size) c.fan.words =
        some c.values := by
      rw [Ext.readList_iff]
      exact ⟨by cases c <;> rfl, ByteArray.extract_append_eq_right hs.symm
        (by rw [hs, Children.size])⟩
    rw [parseLayer?, ite_eq_left sz]
    simp only [vals, bind, Option.bind_some, ByteArray.extract_append_eq_left hs.symm,
      (Children.parse_iff c.fan c.values c).mpr ⟨rfl,rfl⟩, pure]

theorem layer_iff (fan : Fan) (n : Nat) (s : State) (packet : ByteArray) (next : State) :
    layer? fan n s packet = some next ↔
      n < 256 ∧ s.point.length = n ∧ ∃ proof c lam out,
        (proof : ByteArray).size = n * fan.stage.size ∧ (c : Children).fan = fan ∧
        packet = proof ++ c.encode ∧ draw? (mixLink fan s) = some lam ∧
        (claim fan s lam proof).replay fan.stage n = some out ∧
        out.point.length = n ∧ equality s.point out.point * c.gate lam = out.value ∧
        descend? out c = some next := by
  constructor
  · intro h
    unfold layer? at h
    split at h
    · next good =>
      obtain ⟨⟨proof,c⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨lam,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨out,ho,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hs,hc,he⟩ := (parseLayer_iff ..).mp hp
      split at h
      · next gate =>
        exact ⟨good.1,good.2,proof,c,lam,out,hs,hc,he,hm,ho,gate.1,gate.2,h⟩
      · cases h
    · cases h
  · rintro ⟨hn,hs,proof,c,lam,out,hp,hc,he,hm,ho,hpoint,hgate,hd⟩
    rw [layer?, ite_eq_left ⟨hn,hs⟩]
    simp only [bind, Option.bind_some, (parseLayer_iff ..).mpr ⟨hp,hc,he⟩,
      hm, ho, hpoint, hgate, and_self, ↓reduceIte, hd]

theorem descend_two_iff (out : OuterRound.Result) (a b : Node) (next : State) :
    descend? out (.two a b) = some next ↔
      let lo := lowLink out (.two a b)
      ∃ x, draw? lo = some x ∧ next = ⟨lo, x :: out.point, foldPair x a b⟩ := by
  simp only [descend?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem descend_four_iff (out : OuterRound.Result) (a b c d : Node) (next : State) :
    descend? out (.four a b c d) = some next ↔
      let lo := lowLink out (.four a b c d)
      let hi := highLink lo
      ∃ x y, draw? lo = some x ∧ draw? hi = some y ∧
        next = ⟨hi, x :: y :: out.point, foldQuad x y a b c d⟩ := by
  simp only [descend?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  exact ⟨fun ⟨x,hx,y,hy,h⟩ => ⟨x,y,hx,hy,h.symm⟩,
    fun ⟨x,y,hx,hy,h⟩ => ⟨x,hx,y,hy,h.symm⟩⟩

theorem layer_length {fan : Fan} {n : Nat} {s next : State} {packet : ByteArray}
    (h : layer? fan n s packet = some next) : next.point.length = n + fan.bits := by
  obtain ⟨_,_,_,c,_,out,_,rfl,_,_,_,hlen,_,hd⟩ := (layer_iff ..).mp h
  cases c with
  | two a b =>
    obtain ⟨_,_,rfl⟩ := (descend_two_iff ..).mp hd
    rw [List.length_cons, hlen]
    rfl
  | four a b c d =>
    obtain ⟨_,_,_,_,rfl⟩ := (descend_four_iff ..).mp hd
    rw [List.length_cons, List.length_cons, hlen]
    rfl

theorem replay_iff (ctx : Context) (bits : Nat) (proof : ByteArray) (out : State) :
    replay? ctx bits proof = some out ↔
      bits ≤ 257 ∧ proof.size = byteSize bits ∧ ∃ den root,
        proof.extract 0 32 = Ext.encode den ∧
        boundary? ctx.alpha ctx.beta ctx.publicEntries den = some root ∧
        walk? ⟨hashWithPersonal rootDomain (ctx.input bits root), [], root⟩ proof bits = some out := by
  constructor
  · intro h
    unfold replay? at h
    split at h
    · next guard =>
      obtain ⟨den, hd, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s, hs, hw⟩ := Option.bind_eq_some_iff.mp h
      rw [start?, ite_eq_left guard.1] at hs
      obtain ⟨root, hr, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ⟨guard.1, guard.2, den, root, (Ext.read_iff ..).mp hd, hr, hw⟩
    · cases h
  · rintro ⟨depth, size, den, root, hd, hr, hw⟩
    have read := (Ext.read_iff proof 0 den).mpr hd
    simp only [replay?, size, and_self, bind, read, Option.bind_some,
      start?, depth, ↓reduceIte, hr, Option.map_some, hw]

theorem replay_length {ctx : Context} {bits : Nat} {proof : ByteArray} {out : State}
    (h : replay? ctx bits proof = some out) : out.point.length = bits := by
  obtain ⟨_,_,_,root,_,_,hw⟩ := (replay_iff ..).mp h
  cases bits with
  | zero => cases hw; rfl
  | succ n =>
    cases n with
    | zero => exact layer_length hw
    | succ d =>
      rw [walk?] at hw
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp hw
      exact layer_length last

end Cryptix.CertiAkita.OuterGkr
