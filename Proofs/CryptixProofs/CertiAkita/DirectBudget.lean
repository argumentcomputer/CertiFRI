import CryptixProofs.CertiAkita.DirectSecondExact

/-!
# Byte and BLAKE2b block accounting for the two-fold direct prefix

The arithmetic lengths and context lengths are the public v2 handoff
measurements. Hash counts describe a successful straight-line replay
sharing each digest once. They exclude key provisioning, the statement,
the arithmetic verifier, setup generation and the remaining opening.
No physical query or hardness bound is claimed here.
-/

namespace Cryptix.CertiAkita.Direct.Budget

def arithmetic : Profile → Nat
  | .a26 => 28672
  | .a27 => 28736
  | .c30 => 34688

def context : Profile → Nat
  | .c30 => 596
  | _ => 641

def subtotal (a : Profile) :=
  a.heights + arithmetic a + 256 + Reduction.proofBytes a + Second.proofBytes a

theorem measured : subtotal .a26 = 53053 ∧ subtotal .a27 = 53117 ∧ subtotal .c30 = 59952 ∧
    99999 - subtotal .a26 = 46946 ∧ 99999 - subtotal .a27 = 46882 ∧
    99999 - subtotal .c30 = 40047 := by decide +kernel

theorem allowance {front : Front} {x : Input} {cm ar first second : ByteArray}
    {out : Reduction.Pending} {other : Nat}
    (len : x.arithmeticSize = arithmetic x.profile)
    (ok : Second.derivePending? front x cm ar first second = some out) :
    cm.size + ar.size + first.size + second.size + x.profile.heights = subtotal x.profile ∧
      (cm.size + ar.size + first.size + second.size + x.profile.heights + other < 100000 ↔
        other ≤ 99999 - subtotal x.profile) := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨prev,firstOk,secondOk⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨f,q,bytes,count,_,record⟩ := Reduction.derived_exact firstOk
  have tally := record.1.1
  have secondLen := (Second.replay_exact secondOk).1
  have cmLen : cm.size = 256 := by rw [bytes,QuadProduct.encodeRow_size]
  unfold guard at pass
  split at pass
  · unfold subtotal
    omega
  · cases pass

def blocks (parts : List Nat) := (parts.sum + 8*parts.length + 127) / 128

def framedBytes (parts : List Nat) := parts.sum + 8*parts.length

def allRounds (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

def prior (bytes : Nat) := [16,256,bytes,256]

def header (n : Nat) := 264 + 4*n

def rangeBlocks (bytes n : Nat) :=
  allRounds n fun i => blocks (prior bytes ++ [8,8,256,32*i,8,4])

def sumDraw (bytes n off i degree : Nat) :=
  blocks (prior bytes ++ [header n,off,256,32*n,160,32,32,32*i,32*degree,8,8,8,4])

def stage (bytes n start d : Nat) :=
  sumDraw bytes n start 0 0 +
    allRounds n (fun i => sumDraw bytes n (start+4+(32*d+4)*i) i d)

def sumBlocks (bytes n : Nat) :=
  stage bytes n 0 9 + stage bytes n (Reduction.span .range n) 3

def productBlocks (bytes n : Nat) :=
  let pre := framedBytes (prior bytes ++ [header n,Reduction.sumSize n,8])
  let draw := fun i => blocks [pre,32,32,32*i,32,32,8,1,4]
  draw 0 + allRounds (n+2) draw

def foldBlocks (bytes n lanes payload : Nat) :=
  blocks [bytes,256,4] + lanes * blocks [64,8] + rangeBlocks bytes n +
    sumBlocks bytes n + productBlocks bytes n + blocks [bytes,256,payload,32*(n+3)]

def first (a : Profile) :=
  blocks [144,232,context a,256] +
    foldBlocks (size a) (Reduction.dimension a) a.width (Reduction.proofBytes a)

def second (a : Profile) :=
  foldBlocks (256+32*(Reduction.axes a+1)+64) (Second.variables a)
    (Second.blocks a) (Second.proofBytes a)

def calls (a : Profile) :=
  1 + (a.width+4*Reduction.dimension a+7) + (Second.blocks a+4*Second.variables a+7)

theorem a_blocks : first .a26 = 8184 ∧ second .a26 = 6301 ∧
    first .a26 + second .a26 = 14485 ∧ calls .a26 = 843 := by decide +kernel

theorem a27_same : first .a27 = first .a26 ∧ second .a27 = second .a26 ∧
    calls .a27 = calls .a26 := ⟨rfl,rfl,rfl⟩

theorem c_blocks : first .c30 = 9255 ∧ second .c30 = 6916 ∧
    first .c30 + second .c30 = 16171 ∧ calls .c30 = 1491 := by decide +kernel

end Cryptix.CertiAkita.Direct.Budget
