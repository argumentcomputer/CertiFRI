import Cryptix.CertiAkita.Wire
import Cryptix.CertiAkita.TerminalExtract

/-!
# Independent terminal checks for the one-fold reference

This experimental domain binds the public input, every message through
the partials, the nonce and the replayed terminal point. Neither the
original final response nor the extra responses enter the key. One
application fixes the setup, shape, nonce budget and repetition count.
-/

namespace Cryptix.CertiAkita.TerminalBatch

abbrev Word := Fin (2^256) × Fin (2^256)
abbrev Pair (q : Nat) := Fin q × Fin q
abbrev Coordinates (q n : Nat) := Fin q × Fin q × (Fin n → Fin q)
abbrev Rows {q : Nat} (p : Params q) := Fin (2^p.tail) → Pair q

abbrev Context {q : Nat} (p : Params q) (tries : Nat) :=
  Pair q × Coordinates q p.vars × Fin q × Pair q ×
    (Fin (p.tail+2) → Pair q) × Fin q ×
    (Fin (p.tail+2) → Fin q × Pair q) × Fin (tries+1)

abbrev Data {q : Nat} (p : Params q) :=
  Rows p × Rows p × Coordinates q p.tail × Fin q

abbrev Key {q : Nat} (p : Params q) (tries : Nat) := Context p tries × Data p

variable {q : Nat} [NeZero q] (p : Params q) (tries : Nat)

def coordinates (n : Nat) (r : Point q) : Coordinates q n :=
  (r.pack, r.pos, fun i => r.blocks[i.val]?.getD 0)

def rows (xs : List (R q)) : Rows p := fun i =>
  let v := xs[i.val]?.getD 0
  (v.re, v.im)

def expand (xs : Rows p) : List (R q) :=
  List.ofFn fun i => ⟨(xs i).1,(xs i).2⟩

def key (cm : R q) (r : Point q) (v : Fin q) (a : Opening q) (t : Point q) : Key p tries :=
  let b := a.proof
  let ranges := fun i : Fin (p.tail+2) =>
    let m := b.range[i.val]?.getD ⟨0,0⟩
    (m.linear,m.quadratic)
  let fused := fun i : Fin (p.tail+2) =>
    let m := b.fused[i.val]?.getD ⟨0,0,0⟩
    (m.constant,m.quadratic,m.cubic)
  (((cm.re,cm.im),coordinates p.vars r,v,(b.opening.re,b.opening.im),ranges,b.sClaim,
    fused,Fin.ofNat (tries+1) a.nonce),
    rows p b.images,rows p b.terminal.partials,coordinates p.tail t,b.wClaim)

/-- The analysis can reconstruct the whole terminal statement from the
key. In particular the prover cannot supply a different position after a draw. -/
def statement (x : Key p tries) : TerminalExtract.Statement q :=
  let t := x.2.2.2.1
  ⟨p.setup,expand p x.2.1,expand p x.2.2.1,⟨t.1,t.2.1,List.ofFn t.2.2⟩,x.2.2.2.2,p.cap⟩

def terminal (a : Opening q) (t : Point q) : TerminalExtract.Statement q :=
  ⟨p.setup,a.proof.images,a.proof.terminal.partials,t,a.proof.wClaim,p.cap⟩

theorem expand_rows (xs : List (R q)) (h : xs.length = 2^p.tail) :
    expand p (rows p xs) = xs := by
  apply List.ext_getElem (by simp [expand,h])
  intro i _ hi
  simp [expand,rows,List.getElem?_eq_getElem hi]

theorem blocks (r : Point q) {n : Nat} (h : r.blocks.length = n) :
    List.ofFn (coordinates n r).2.2 = r.blocks := by
  apply List.ext_getElem (by simp [h])
  intro i _ hi
  simp [coordinates,List.getElem?_eq_getElem hi]

theorem key_statement (cm : R q) (r : Point q) (v : Fin q) (a : Opening q) (t : Point q)
    (hi : a.proof.images.length = 2^p.tail) (hp : a.proof.terminal.partials.length = 2^p.tail)
    (ht : t.blocks.length = p.tail) :
    statement p tries (key p tries cm r v a t) = terminal p a t := by
  simp only [statement,key,expand_rows p _ hi,expand_rows p _ hp,blocks t ht]
  rfl

/-- Two bits per terminal block, in exactly the tagged verifier's order. -/
def sign (u : Word) (i : Nat) : FoldExtract.Sign :=
  let j := if i < 128 then Fin.ofNat 4 (u.2.val / 4^i)
    else Fin.ofNat 4 (u.1.val / 4^(i-128))
  FoldExtract.Sign.ofFin j

def check (st : TerminalExtract.Statement q) (u : Word)
    (z : TerminalExtract.Response q) : Bool :=
  TerminalExtract.check st (fun i => sign u i.val) z

/-- The same context, nonce and statement are used in every slot. -/
def checkAll (k : Nat) (oracle : Key p tries × Fin k → Word) (x : Key p tries)
    (zs : Fin k → TerminalExtract.Response q) : Bool :=
  let st := statement p tries x
  (List.finRange k).all fun i => check st (oracle (x,i)) (zs i)

theorem checkAll_iff (k : Nat) (oracle : Key p tries × Fin k → Word)
    (x : Key p tries) (zs : Fin k → TerminalExtract.Response q) :
    checkAll p tries k oracle x zs = true ↔
      ∀ i, check (statement p tries x) (oracle (x,i)) (zs i) = true := by
  simp [checkAll]

end Cryptix.CertiAkita.TerminalBatch
