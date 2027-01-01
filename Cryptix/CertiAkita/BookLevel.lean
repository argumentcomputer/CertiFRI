import Cryptix.CertiAkita.BookRoot
import Cryptix.CertiAkita.BookSumStage1
import Cryptix.CertiAkita.BookWireTerminal

/-!
# Public fold schedule and first-stage replay

One nonterminal level starts with an opening payload, a response
nonce and a variable-width sparse tape. It continues with a commitment
to the next witness, the ring-switch point and the complete range
argument. The terminal input digest is absorbed at the last nonterminal
level. No length or work parameter is selected by the proof.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)

structure Format where
  hWidth : Nat
  foldBits : Nat
  tapeBytes : Nat
  nextWidth : Nat
  mixBits : Nat
  tau1Bits : Nat
  deriving DecidableEq

/-- For these profiles, the count of row-index challenges is the
same as the work width for that vector plus one. -/
def Format.rowBits (f : Format) := f.tau1Bits + 1

def formats : Profile → Array Format
  | .nv32 => #[⟨16,10,33024,16,11,3⟩,⟨16,8,3856,16,10,3⟩,
      ⟨16,6,640,16,7,3⟩,⟨16,5,464,16,7,3⟩,⟨16,4,192,128,7,3⟩,
      ⟨64,4,6112,64,7,3⟩,⟨64,2,4864,1280,7,2⟩]
  | .nv30 => #[⟨16,9,16512,16,11,3⟩,⟨16,8,3872,16,8,3⟩,
      ⟨16,6,848,16,7,3⟩,⟨16,5,384,16,7,3⟩,⟨16,4,176,128,7,3⟩,
      ⟨64,4,6112,64,7,3⟩,⟨64,2,4864,1280,7,2⟩]
  | .nv28 => #[⟨16,9,8192,16,11,3⟩,⟨16,7,1888,16,8,3⟩,
      ⟨16,6,544,64,7,3⟩,⟨64,5,9024,128,7,2⟩,⟨64,4,6112,64,7,3⟩,
      ⟨64,2,4864,1280,7,2⟩]

theorem format_count (p : Profile) :
    (formats p).size = (BookSum.levels p.nv).size ∧
    (formats p).size + 1 = (BookWire.levels p).length := by
  cases p <;> decide +kernel

def digest? (c : Cursor) : Option (ByteArray × Cursor) := do
  let f :: fs := c.frames | none
  guard (decide (f.site = Fp128.Wire.Site.digest))
  let .digest bs := f.message | none
  guard (bs.size == 32)
  return (bs,⟨BookSponge.absorb c.state bs,fs⟩)

def levelDigest? (fmt : Format) (c : Cursor) : Option (Option ByteArray × Cursor) :=
  if fmt.nextWidth = 1280 then do
    let (d,c) ← digest? c
    pure (some d,c)
  else some (none,c)

def setupLevel? (fmt : Format) (n : Nat) (c : Cursor) : Option (Setup × Option ByteArray) := do
  let (payload,c) ← fields? fmt.hWidth c
  let (v,c) ← fold? c
  let (tape,c) ← challengeTape? fmt.foldBits fmt.tapeBytes c
  let (next,c) ← fields? fmt.nextWidth c
  let (digest,c) ← levelDigest? fmt c
  let (alpha,c) ← scalar? fmt.mixBits c
  let (tau0,c) ← draw? 5 n c
  let (tau1,c) ← draw? fmt.tau1Bits fmt.rowBits c
  return (⟨payload,v,tape,next,alpha,tau0,tau1,c⟩,digest)

def Rounds.pass (r : Rounds) : BookSum.Pass := ⟨r.bodies,r.challenges⟩

structure Tree where
  products : Array BookSum.Product
  leaf : BookSum.Pass
  image : F
  direct : Option BookSum.Direct
  deriving DecidableEq

def Tree.validate? (p : Profile) (i : Nat) (tau0 : Array F) (tree : Tree) : Option BookSum.Endpoint :=
  BookSum.stage1? p.nv i tau0 tree.products tree.leaf tree.image tree.direct

/-- The next scalar depends on the preceding child claims and gamma.
The verifier reconstructs it here before absorbing the next header. -/
def products? (n : Nat) :
    List Nat → F → Nat → Cursor → Option (Array BookSum.Product × F × Cursor)
  | [],claim,_,c => some (#[],claim,c)
  | a::rest,claim,lanes,c => do
    let r ← receive? n a (if a = 2 then 2 else 3) claim c
    let (child,c) ← fields? (a * lanes) r.remaining
    let bits := if a = 2 then 1 else if lanes = 1 then 2 else 3
    let (gamma,c) ← scalar? bits c
    let next := BookSum.eval gamma child.toList
    let (ps,last,c) ← products? n rest next (a*lanes) c
    return (#[⟨r.pass,child,gamma⟩] ++ ps,last,c)

def tree? (level : BookSum.Level) (c : Cursor) : Option (Tree × Cursor) := do
  let arities ← BookSum.arities? level.basis
  let (products,claim,c) ← products? level.rounds arities 0 1 c
  if level.cap.isSome then
    let (square,c) ← value? c
    let (subclaims,c) ← fields? 0 c
    let (merge,c) ← scalar? 1 c
    let r ← receive? level.rounds 5 3 (claim + merge * square) c
    let (vs,c) ← fields? 1 r.remaining
    let (image,c) ← value? c
    let (eta,c) ← scalar? 1 c
    return (⟨products,r.pass,image,some ⟨square.val,subclaims,vs,merge,eta⟩⟩,c)
  else
    let r ← receive? level.rounds 4 3 claim c
    let (image,c) ← value? r.remaining
    return (⟨products,r.pass,image,none⟩,c)

structure First where
  prepared : Setup
  digest : Option ByteArray
  tree : Tree
  endpoint : BookSum.Endpoint
  binary : F
  mix : F
  remaining : Cursor

def binary? (fmt : Format) (c : Cursor) : Option (F × Cursor) :=
  if fmt.hWidth = 16 then scalar? 1 c else some (0,c)

def first? (p : Profile) (i : Nat) (c : Cursor) : Option First := do
  let fmt ← (formats p)[i]?
  let level ← (BookSum.levels p.nv)[i]?
  let (s,digest) ← setupLevel? fmt level.rounds c
  let (tree,c) ← tree? level s.remaining
  let endpoint ← tree.validate? p i s.tau0
  let (binary,c) ← binary? fmt c
  let (mix,c) ← scalar? 1 c
  return ⟨s,digest,tree,endpoint,binary,mix,c⟩

end Cryptix.CertiAkita.Book
