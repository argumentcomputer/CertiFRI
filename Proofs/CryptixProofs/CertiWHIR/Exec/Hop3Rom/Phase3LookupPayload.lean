import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupMessage
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupDraws

/-! # The installed lookup challenges on the accepting tape

The pinned vector that the ROM observed determines the input of the
verifier's lookup draw. Either an installed sampler exhausted its bound
or both challenge registers and all ten coordinates match the verifier.
The fork is saved before γ is observed for the next shard. -/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open NextRestart (Mem handle)
open private ExtSlice.room_of_le from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtObserve

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {m : Mem} {s : VmState} {fuel sp : Nat} {c : V7Challenger} {z0 : GoldilocksExt5}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {pins : Pins.Batch}

/-- The surviving tape, coordinate values and the clean fork from the
same successful draw. The exhaustion branch keeps its actual sample equation. -/
def LookupMessage.Outcome (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape)
    (fuel : Nat) (s : VmState) (m : Mem) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (c : V7Challenger) (z0 : GoldilocksExt5)
    (sp : Nat) (pins : Pins.Batch) : Prop :=
  LookupMessage.Exhausted c pins ∨
    ∃ (b g : V7Challenger) (x y : GoldilocksExt5) (k : Nat) (u : VmState),
      LookupMessage.installed c pins = (x,y,v7BatchChallenger.observe ⟨g,true⟩ (.ext y)) ∧
      (c.observeBytes ⟨(LookupMessage.payload pins).toArray⟩).sampleExt5Aux 64 = (b,some x) ∧
      (b.observeBytes ⟨(ExtSlow.bytes x).toArray⟩).sampleExt5Aux 64 = (g,some y) ∧
      k < fuel ∧ s.step < u.step ∧ u.pc = 7609 ∧
      LookupCalls.Drawn tape m s.mem u.mem sys pre b g z0 x y sp pins ∧
      LookupLimbs.Slots u.mem x y ∧
      MemAgreeOn (fun a => LookupCalls.frame sp a ∧ LookupLimbs.frame a) s.mem u.mem ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape k u = some true

/-- Continue the same run after reading its pinned values. The original
handle bound at PC 7263 covers both subsequent samplers and the β write. -/
theorem ProductionRom.lookup_payload (ok : ProductionRom.checkLookupLimbs prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (pc : s.pc = 7482) (obs : Pins.Observed tape m s.mem sys pre c z0 sp pins)
    (room : 8*(handle m+99320)+8 < Goldilocks.order)
    (cont : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel s = some true) :
    LookupMessage.Outcome prog pubIo tape fuel s m sys pre c z0 sp pins := by
  rcases LookupMessage.draws c pins obs.positive with failed | ⟨b,g,x,y,db,dg,eq⟩
  · exact .inl failed
  have initial : handle s.mem ≤ handle m+63128 := obs.handles
  have le : handle s.mem+36192 ≤ handle m+99320 := by omega
  obtain ⟨k,u,hk,hu,pu,⟨draw,slots,keep⟩,ru⟩ :=
    LookupCalls.exec_draws_limbs (sys := sys) (pre := pre) (z0 := z0) (m := m)
      (pins := pins) (c := c) ok lo hi db dg fuel s pc
      ⟨obs,ExtSlice.room_of_le le room⟩ cont
  exact .inr ⟨b,g,x,y,k,u,eq,db,dg,hk,hu,pu,draw,slots,keep,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.lookup_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.lookup_payload

end Cryptix.CertiWHIR.Exec.Hop3Rom
