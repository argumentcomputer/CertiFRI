import CryptixProofs.CertiAkita.QuadSuccessorAddress

/-!
# From the public bytes to the measured verifier trace

The executable collects quadratic values. The analysis probes the
same BLAKE2b-512 space one coordinate at a time. The conversion works
also on rejected draws. Out-of-domain key defaults are unreachable.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space payload put put_size put_inj blake)
open LinkPath (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open scoped Classical

def label (h : Header) (xs : List E) : Space :=
  if live : xs.length < dimension h.profile then address h xs live
  else address h [] (profile_width h.profile).1

def oracle (H : Hash) (h : Header) (xs : List E) := H (label h xs)

def key (h : Header) : Nibble.Address := fun xs => label h (xs.map QuadField.equiv.symm)

theorem key_code (h : Header) (xs : List L) : LinkCoin.tagCode (key h xs) = 274 := by
  unfold key label
  split <;> exact address_code ..

theorem key_model (h : Header) (xs : List E) :
    key h (xs.map model) = label h xs := by
  rw [key,List.map_map,show QuadField.equiv.symm ∘ model = id from rfl,List.map_id]

theorem collect_eq {f g : List E → Digest64} {n : ℕ} (same : ∀ xs, xs.length < n → f xs = g xs)
    (i : ℕ) (xs : List E) (room : xs.length+i ≤ n) :
    collect f i xs = collect g i xs := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    rw [collect,collect,same xs (by omega)]
    cases QuadDraw.draw? (g xs) with
    | none => rfl
    | some x => exact ih (xs ++ [x]) (by simp;omega)

theorem collected_blake (h : Header) :
    collect (oracle blake h) (dimension h.profile) [] =
      collect (challenge h) (dimension h.profile) [] := by
  refine collect_eq (n:=dimension h.profile) ?_ _ _ (by simp)
  intro xs live
  rw [oracle,label,dite_eq_left live,address_blake]

theorem sampling (h : Header) (H : Hash) (n : ℕ) (xs : List E) :
    (Nibble.sample (key h) n (xs.map model)).run H =
      (collect (oracle H h) n xs).map (List.map model) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Nibble.sample,Cryptix.CertiFRI.Oracle.OracleComp.run_queryBind,collect,key_model]
    unfold oracle
    cases QuadDraw.draw? (H (label h xs)) with
    | none => rfl
    | some x =>
      have step := ih (xs ++ [x])
      rw [List.map_append] at step
      exact step

theorem collect_length {f : List E → Digest64} {n : ℕ} {xs ys : List E}
    (yes : collect f n xs = some ys) : ys.length = xs.length+n := by
  induction n generalizing xs with
  | zero => rw [collect] at yes;rw [Option.some.inj yes,Nat.add_zero]
  | succ n ih =>
    rw [collect] at yes
    obtain ⟨x,_,rest⟩ := Option.bind_eq_some_iff.mp yes
    have eq := ih rest
    simp at eq
    omega

open Cryptix.CertiWHIR (WhirHashOracle blake2bWhirOracle)

def request (H : Hash) :=
  requestWith blake2bWhirOracle (QuadRoot.oracle H) (QuadPath.channel H)
    (QuadFold.oracle H) (oracle H)

theorem request_blake : request blake = request? := by
  funext x b raw
  rw [request,request?,QuadRoot.oracle_blake,QuadPath.channel_blake,QuadFold.oracle_blake]
  simp only [requestWith,collected_blake]

theorem request_iff (H : Hash) (x : WideAir.Public) (b : Packet) (raw : ByteArray) (r : Request) :
    request H x b raw = some r ↔
      parse? b raw = some r.header ∧ QuadFold.issue blake2bWhirOracle H x b = some r.issue ∧
      collect (oracle H r.header) (dimension r.header.profile) [] = some r.point := by
  unfold request requestWith QuadFold.issue
  constructor
  · intro yes
    obtain ⟨h,ph,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨out,issue,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨xs,draw,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj last
    exact ⟨ph,issue,draw⟩
  · rintro ⟨parse,issue,draw⟩
    simp only [Option.bind_eq_bind,parse,issue,draw,Option.bind_some,Option.pure_def]

end Cryptix.CertiAkita.QuadSuccessor.Radix16
