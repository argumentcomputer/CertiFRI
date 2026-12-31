import CryptixProofs.CertiAkita.ReprogramIndexed
import CryptixProofs.CertiAkita.CoordinateAdaptive
import CryptixProofs.CertiAkita.PairedPublicRelation

/-!
# The measured ticket of the public verifier

The full statement, AIR request, partial table, opening message and
nonce are determined by the selected address. B inputs and response
bytes are read from the final output. The reduction enforces the
actual work bits and both row checks at the same refreshed answer.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Fp128 OuterGkr
open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open Qrom.Reprogram
open Quantum.Track (Seed)
open scoped Classical

abbrev HeadKey := Family.Prefix Public.Statement
abbrev Address := Public.Statement × Ticket
abbrev Front := HeadKey → Digest64
abbrev Table := Address → Answers
abbrev Reply := Quantum.Track.Adaptive.Reply

def packetBytes (bs : ByteArray) := ((parse? bs).map Prod.snd).getD .empty

def choose (context : Digest64 → Context) (H : Front) (bs : ByteArray) : Address :=
  let st := label bs
  (st,selected (Family.airCoins H st) (context st.claim) st.cm (packetBytes bs))

def reply (bs : ByteArray) (other : Bool) : Reply :=
  match Paired.decode? (packetBytes bs) with
  | none => (Vector.replicate 8 (Vector.replicate 512 0),
      Vector.replicate 52 (Vector.replicate 512 0))
  | some o => (o.first.inputs, if other then o.second else o.first.z)

def seed (h : Answers) (other : Bool) : Seed :=
  if other then (Quantum.Track.words (fun i => h ⟨8+i.val,by omega⟩)).1
  else (Quantum.Track.words (fun i => h ⟨i.val,by omega⟩)).1

theorem seed_left (h : Answers) : Quantum.Track.sample (seed h false) = left h :=
  (Quantum.Track.deployed _).symm

theorem seed_right (h : Answers) : Quantum.Track.sample (seed h true) = right h :=
  (Quantum.Track.deployed _).symm

def passes (s : Setup) (x : Address) (h : Answers) (bs : ByteArray) : Prop :=
  x.1.cm = x.2.1.cm ∧ work (h 16) = true ∧
    ∀ other, Quantum.Track.Adaptive.check s x.2 (seed h other) (reply bs other)

variable {s : Setup} {context : Digest64 → Context} {bs : ByteArray} {H : Front}
  {G : Table} {x : Address} {h : Answers}

theorem accepted (run : (program s context bs).run (Indexed.join H G) = true) :
    passes s (choose context H bs) (G (choose context H bs)) bs := by
  have ok := run
  rw [program_run] at ok
  obtain ⟨st,b,parsed,_⟩ := (verify_iff ..).mp ok
  rw [at_label s context _ _ parsed] at run
  change Paired.verifyWith (Family.airCoins H st) (fun k => G (st,k.1) k.2)
    s (context st.claim) st.cm b = true at run
  obtain ⟨o,r,p,read,request,pt,paid,l,rgt⟩ := (accepted_iff ..).mp run
  have value : choose context H bs = (st,ticket st.cm r p o) := by
    simp only [choose,label,packetBytes,parsed,Option.map_some,Option.getD_some,
      selected_eq read request pt]
  rw [value]
  refine ⟨rfl,paid,?_⟩
  intro other
  simp only [reply,packetBytes,parsed,Option.map_some,Option.getD_some,read]
  cases other
  · apply (Quantum.Track.Adaptive.check_ticket s st.cm o _ pt).mpr
    rw [seed_left]
    exact l
  · apply (Quantum.Track.Adaptive.check_again s st.cm o _ pt).mpr
    rw [seed_right]
    exact rgt

theorem at_query (selected : choose context H bs = x)
    (run : (program s context bs).run (Indexed.join H (Function.update G x h)) = true) :
    passes s x h bs := by
  have ok := accepted run
  rwa [selected,Function.update_self] at ok

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
