import CryptixProofs.CertiAkita.QuadSuccessorSumAddress

/-!
# Exact sequential verifier replay

Both the byte parser and the bounded oracle program stop on a
noncanonical coordinate, failed work or bad terminal equation. No
parser-independent round values are supplied to the program.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

open OracleReplay (trace trace_bind)

abbrev Program (α : Type) := OracleComp (fun _ : Space => Digest64) (Option α)

def oracle (H : Hash) (q : Query) : Digest64 :=
  if h : q.live then H (addr q h) else concrete q

theorem oracle_blake : oracle blake = concrete := by
  funext q
  rw [oracle]
  split
  · exact addr_blake ..
  · rfl

def probe {α : Type} (q : Query) (k : E → Program α) : Program α :=
  if h : q.live then .queryBind (addr q h) (fun d =>
    match QuadDraw.draw? d with
    | some x => k x
    | none => .pure none)
  else .pure none

theorem run_probe {α : Type} (q : Query) (k : E → Program α) (H : Hash) :
    (probe q k).run H = (ask (oracle H) q).bind (fun x => (k x).run H) := by
  by_cases h : q.live
  · rw [probe,dite_eq_left h,OracleComp.run_queryBind,ask,ite_eq_left h,
      oracle,dite_eq_left h]
    cases QuadDraw.draw? (H (addr q h)) <;> rfl
  · rw [probe,dite_eq_right h,ask,ite_eq_right h];rfl

theorem cost_probe {α : Type} (q : Query) (k : E → Program α) {n : ℕ}
    (cost : ∀ x, (k x).QueryBound n) : (probe q k).QueryBound (n+1) := by
  unfold probe
  split
  · intro d
    dsimp only
    split
    · exact cost _
    · trivial
  · trivial

def steps (h : Header) (raw : ByteArray) (s : Stage) (b : E) :
    ℕ → ℕ → Cursor → Program Cursor
  | 0, _, c => .pure (some c)
  | n+1, off, c =>
    match QuadField.read? raw off, readN raw (s.phase.degree-1) (off+32) with
    | some a, some hi =>
      probe (mkQuery h raw off s b c (a::hi)) fun r =>
        steps h raw s b n (off+stride s.phase) (advance c a hi r)
    | _, _ => .pure none

def finish (raw : ByteArray) (off : ℕ) (s : Stage) (b : E) (c : Cursor) : Option Claims := do
  let v ← values? raw off
  guard (c.claim = weight s.target c.point * mix b (applyGate s.phase v))
  return ⟨c.point,v⟩

def stage (h : Header) (raw : ByteArray) (off : ℕ) (s : Stage) : Program Claims :=
  probe (initialQ h raw off s) fun b =>
    let n := dimension h.profile
    (steps h raw s b n (off+4) (beginAt s b)).bind
      (fun c => .pure (c.bind (finish raw (off+4+n*stride s.phase) s b)))

def Good (h : Header) (raw : ByteArray) :=
  raw.size = proofSize h.profile ∧ h.packet.size + extra h.profile + raw.size < 100000

instance (h : Header) (raw : ByteArray) : Decidable (Good h raw) := by unfold Good;infer_instance

def verification (r : Request) (raw : ByteArray) : Program Claims :=
  if Good r.header raw then
    (stage r.header raw 0 ⟨.range,r.point,fun _ => 0⟩).bind fun c =>
      match c with
      | none => .pure none
      | some z => stage r.header raw (span .range (dimension r.header.profile))
          ⟨.square,z.point,z.values⟩
  else .pure none

theorem run_steps (h : Header) (raw : ByteArray) (s : Stage) (b : E)
    (n off : ℕ) (c : Cursor) (H : Hash) :
    (steps h raw s b n off c).run H = rounds (oracle H) h raw s b n off c := by
  induction n generalizing off c with
  | zero => rfl
  | succ n ih =>
    rw [steps,rounds]
    cases QuadField.read? raw off <;> cases readN raw (s.phase.degree-1) (off+32) <;>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_none,run_probe,
        OracleComp.run_pure,ih]

theorem run_stage (h : Header) (raw : ByteArray) (off : ℕ) (s : Stage) (H : Hash) :
    (stage h raw off s).run H = stage? (oracle H) h raw off s := by
  simp only [stage,run_probe,OracleComp.run_bind,OracleComp.run_pure,run_steps]
  rfl

theorem run_verification (r : Request) (raw : ByteArray) (H : Hash) :
    (verification r raw).run H = reduce (oracle H) r raw := by
  rw [verification,reduce]
  split
  · next ok =>
    simp only [Good] at ok
    simp only [guard,ite_eq_left ok,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
      OracleComp.run_bind,run_stage]
    cases stage? (oracle H) r.header raw 0 ⟨.range,r.point,fun _ => 0⟩ with
    | none => rfl
    | some z => exact run_stage ..
  · next bad =>
    unfold Good at bad
    simp [guard,bad]

theorem cost_steps (h : Header) (raw : ByteArray) (s : Stage) (b : E)
    (n off : ℕ) (c : Cursor) : (steps h raw s b n off c).QueryBound n := by
  induction n generalizing off c with
  | zero => trivial
  | succ n ih =>
    rw [steps]
    split
    · exact cost_probe _ _ fun _ => ih ..
    · trivial

theorem cost_stage (h : Header) (raw : ByteArray) (off : ℕ) (s : Stage) :
    (stage h raw off s).QueryBound (dimension h.profile + 1) := by
  unfold stage
  apply cost_probe
  intro b
  exact (cost_steps ..).bind (m:=0) (fun _ => by trivial)

theorem cost_verification (r : Request) (raw : ByteArray) :
    (verification r raw).QueryBound 56 := by
  rw [verification]
  split
  · have hi := (profile_width r.header.profile).2.1
    refine OracleComp.QueryBound.mono
      ((cost_stage ..).bind (m:=dimension r.header.profile+1) ?_) (by omega)
    intro o
    cases o with
    | none => trivial
    | some x => exact cost_stage ..
  · trivial

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
