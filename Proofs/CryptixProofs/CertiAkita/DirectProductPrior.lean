import CryptixProofs.CertiAkita.DirectProductProgram

/-!
# The pre-batch byte string determines the direct product problem

At fixed public input, equality of physical keys determines the
prior opening, both image paths, the range context and all range
messages. The five claims must come from replay on that context.
This does not assume injectivity of the hash.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadSuccessor.Radix16
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open Reduction (RangeContext)
open QuadProduct (encodeRow encodeRow_size)

def Instance.anchored (x : Input) : Instance → Prop
  | .source h _ setup => h.x = x ∧ Valid x h.cm h.q ∧
      QuadSetup.derive? x.profile.capacity = some setup
  | .carried h _ setup => h.a = x.profile ∧
      QuadSetup.derive? x.profile.capacity = some setup

structure Registered (x : Input) (H : Hash) (e : Edge) (p : Instance)
    (sc : ByteArray) : Prop where
  edge : p.layout.edge = e
  prior : p.anchored x
  shape : Ready p.layout p.context
  size : sc.size = Reduction.sumSize p.layout.n
  claims : (DigitCheck.run p.layout p.context sc).run H = some p.claims
  count : p.claims.point.length = p.layout.n

variable {x : Input} {e : Edge} {p t : Instance} {sc bs : ByteArray} {H : Hash}

theorem prior_bound (ok : Registered x H e p sc) :
    (p.pre sc).extract 8 24 = e.tag ∧ (p.pre sc).size ≤ 32768 :=
  ok.edge ▸ prefix_live ok.shape ok.size

theorem header_inj {h k : RangeContext} (eq : h.bytes = k.bytes) :
    h.next = k.next ∧ h.nonces = k.nonces := by
  rw [RangeContext.bytes,RangeContext.bytes] at eq
  have left := ByteArray.append_inj_left eq
    (by rw [ByteArray.size_append,ByteArray.size_append,encodeRow_size,encodeRow_size])
  rw [left,ByteArray.append_right_inj] at eq
  rw [ByteArray.append_right_inj] at left
  exact ⟨Option.some.inj (((image_iff ..).mpr rfl).symm.trans ((image_iff ..).mpr left)),eq⟩

theorem prior_fields (h : Registered x H e p sc) (k : Registered x H e t bs)
    (key : p.pre sc = t.pre bs) : p.context = t.context ∧ p.layout = t.layout ∧ sc = bs := by
  have cap : (p.pre sc).size ≤ DigitCheck.limit :=
    (prior_bound h).2.trans (by decide)
  have eq := frame_inj (xs:=p.context.prior ++ [p.context.bytes,sc,le 8 p.context.nv])
    (ys:=t.context.prior ++ [t.context.bytes,bs,le 8 t.context.nv]) cap key
  have len := (DigitCheck.prior_length h.shape).trans (DigitCheck.prior_length k.shape).symm
  have eq1 := List.append_inj_left eq len
  have eq2 := List.append_inj_right eq len
  simp only [List.cons.injEq] at eq2
  obtain ⟨header,wire,dims,_⟩ := eq2
  obtain ⟨row,ns⟩ := header_inj header
  have pn := h.shape.2.1
  have tn := k.shape.2.1
  have nv := DigitCheck.layout_word
    ((pn.trans_le p.layout.fits.2.2.2.2.1).trans_lt (by decide))
    ((tn.trans_le t.layout.fits.2.2.2.2.1).trans_lt (by decide)) dims
  have same := Shape.determined (h.edge.trans k.edge.symm) (pn.symm.trans (nv.trans tn))
  have n := h.shape.1.trans ((congrArg Shape.n same).trans k.shape.1.symm)
  exact ⟨RangeContext.mk.injEq .. |>.mpr ⟨nv,n,eq1,row,ns⟩,same,wire⟩

private theorem image_eq {a b : Image} (eq : encodeRow a = encodeRow b) : a = b :=
  Option.some.inj (((image_iff ..).mpr rfl).symm.trans ((image_iff ..).mpr eq))

private theorem source_header {a b : Reduction.Header} (ha : a.x = x) (hb : b.x = x)
    (v : Valid x a.cm a.q) (w : Valid x b.cm b.q)
    (eq : a.rangeContext = b.rangeContext) : a = b := by
  have prior : a.prior = b.prior := congrArg RangeContext.prior eq
  simp only [Reduction.Header.prior,ha,hb,List.cons.injEq] at prior
  obtain ⟨_,cm,req,opening,_⟩ := prior
  have row := image_eq cm
  have same : a.q = b.q := by
    have run := parse_canonical v
    rw [row,req,parse_canonical w] at run
    exact (Option.some.inj run).symm
  exact Reduction.Header.mk.injEq .. |>.mpr ⟨ha.trans hb.symm,row,same,image_eq opening,
    congrArg RangeContext.next eq,congrArg RangeContext.nonces eq⟩

private theorem carried_header {a b : Second.Header} (ha : a.a = x.profile) (hb : b.a = x.profile)
    (eq : a.rangeContext = b.rangeContext) : a = b := by
  have prior : a.prior = b.prior := congrArg RangeContext.prior eq
  simp only [Second.Header.prior,List.cons.injEq] at prior
  obtain ⟨_,_,prev,opening,_⟩ := prior
  exact Second.Header.mk.injEq .. |>.mpr ⟨ha.trans hb.symm, TraceLine.pending_injective prev,
    image_eq opening,congrArg RangeContext.next eq,congrArg RangeContext.nonces eq⟩

theorem prior_unique (h : Registered x H e p sc) (k : Registered x H e t bs)
    (key : p.pre sc = t.pre bs) : p = t := by
  obtain ⟨ctx,layout,wire⟩ := prior_fields h k key
  have run := h.claims
  rw [ctx,layout,wire,k.claims] at run
  have claims := (Option.some.inj run).symm
  have hp := h.prior
  have tp := k.prior
  cases p <;> cases t
  · obtain ⟨ah,av,az⟩ := hp
    obtain ⟨bh,bv,bz⟩ := tp
    exact Instance.source.injEq .. |>.mpr ⟨source_header ah bh av bv ctx,
      claims,Option.some.inj (az.symm.trans bz)⟩
  · cases layout
  · cases layout
  · obtain ⟨ah,az⟩ := hp
    obtain ⟨bh,bz⟩ := tp
    exact Instance.carried.injEq .. |>.mpr ⟨carried_header ah bh ctx,
      claims,Option.some.inj (az.symm.trans bz)⟩

end Cryptix.CertiAkita.Direct.Product
