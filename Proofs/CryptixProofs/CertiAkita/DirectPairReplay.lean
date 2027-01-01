import CryptixProofs.CertiAkita.DirectPairBank

/-!
# Bounded reconstruction of a child's incoming request

The oracle script reads the signed digest array once, replays the
first range and product checks, and parses the second header from
the resulting endpoint. Every branch, including a malformed packet,
respects the same uniform query cap.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open Cryptix.CertiAkita.Direct.Sequential (Evaluation afterFirst nextHeader)

def firstRequest (b : Packet) (h : Header) (c : Claims) : Program Evaluation :=
  match left b h c with
  | none => .pure none
  | some r =>
    (bankReads (parentSeed h) h.x.profile.width).bind fun table =>
      andThen? (@Request.run _ (ShellTape.ofHash table) r) fun z =>
        .pure (some ⟨z.1,z.2,Reduction.nextSession h b.first z.1 z.2⟩)

theorem request_bound (b : Packet) (h : Header) (c : Claims) :
    (firstRequest b h c).QueryBound (h.x.profile.width + 29) := by
  unfold firstRequest
  split
  · trivial
  · next r _ =>
    refine (bank_bound ..).bind fun table => ?_
    exact bound_next (m:=0) (@Product.cost _ (ShellTape.ofHash table)
      r.problem r.sumProof r.productProof) (fun _ => by trivial)

theorem request_cache (b : Packet) (h : Header) (c : Claims) (r : Request) (H : Hash)
    (ok : left b h c = some r) :
    (@Request.run _ (ShellTape.ofHash (sourceTape h H)) r).run H =
      (@Request.run _ (tape H) r).run (outside H) := by
  obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain rfl := Option.some.inj eq
  simp only [Request.run,verify_cache,@unmasked _ (tape H)]

theorem request_exact (b : Packet) (h : Header) (c : Claims) (H : Hash) :
    (firstRequest b h c).run H = @process₁ _ (tape H) (outside H) b h c := by
  unfold firstRequest process₁
  cases ok : left b h c with
  | none => simp only [OracleComp.run_pure,Option.bind_eq_bind,Option.bind_none]
  | some r =>
    have cache := request_cache b h c r H ok
    unfold sourceTape at cache
    simp only [OracleComp.run_bind,run_next,OracleComp.run_pure,cache,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]

def carry (b : Packet) (h : Header) : Program Second.Header :=
  andThen? (firstTicket b h).verify fun c =>
    andThen? (firstRequest b h c) fun z => .pure (nextHeader b (z.pending h.next))

def cap (a : Profile) := 80+(a.width+29)

theorem carry_bound (b : Packet) (h : Header) :
    (carry b h).QueryBound (cap h.x.profile) :=
  bound_next (DigitCheck.upper ..) fun c =>
    bound_next (m:=0) (request_bound b h c) fun _ => by trivial

theorem carry_exact (f : Front) (b : Packet) (h : Header) (H : Hash) :
    (carry b h).run H = (afterFirst (frozen f H) b H h).bind (nextHeader b) := by
  simp only [carry,run_next,OracleComp.run_pure,request_exact,afterFirst,frozen,pipeline,
    Option.bind_eq_bind,Option.pure_def,Option.bind_assoc,Option.bind_some]

def head? (f : Front) (b : Packet) := start (reader f) b blake

theorem read_head (f : Front) (b : Packet) (H : Hash) :
    head? f b = start (frozen f H) b H := by
  simp only [head?,reader,start,frozen,pipeline]

def replay (f : Front) (b : Packet) : Program Second.Header :=
  match head? f b with
  | some h => carry b h
  | none => .pure none

theorem replay_bound (f : Front) (b : Packet) : (replay f b).QueryBound (cap b.x.profile) := by
  unfold replay
  split
  · next h ok =>
    rw [read_head f b blake] at ok
    let inst := tape blake
    have bound := (initial_request (front:=f) (H:=blake) (b:=b) (h:=h) ok).1
    rw [← bound]
    exact carry_bound b h
  · trivial

theorem replay_exact (f : Front) (b : Packet) (H : Hash) :
    (replay f b).run H = Sequential.middle (frozen f H) b H := by
  rw [replay,Sequential.middle,Sequential.first,← read_head]
  cases head? f b
  · rfl
  · exact carry_exact f b _ H

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
