import CryptixProofs.CertiAkita.V7RecordPhase

/-!
# A single canonical log of the commitment and terminal inputs

Each list entry is the actual bounded parent input, including its
round and predecessor digest. The most recent entry comes first.
A final arity of zero rounds uses the tensor output immediately.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
def turn (i : ℕ) : PrefixChain.Phase := Fin.ofNat _ (6+i)

theorem turn_round {i : ℕ} (bound : i ≤ 32) :
    PrefixChain.epoch (turn i) = (7+i:ℕ).toUInt64 := by
  unfold turn PrefixChain.epoch
  change ((6+i)%18446744073709551615+1).toUInt64 = _
  rw [Nat.mod_eq_of_lt (by omega),show 6+i+1=7+i by omega]

def commit (sys : System5) (extra : ℕ) (π : Shard) (i : ℕ) :=
  put sys extra (turn i)
    (RecoverLoop.msg π.openingProof.commitPhaseCommits π.openingProof.commitPowWitnesses i)

def finish (sys : System5) (extra : ℕ) (hdr : Header) (π : Shard) (i : ℕ) :=
  put sys extra (turn i) (ending (arities sys hdr) π)

namespace Witness

variable {sys : System5} {extra : ℕ} {b : BatchBounds} {vk : Digest64}
  {outside : Table} {k : Fin 33} {G : Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

def digest := RecoverLoop.state u.T u.d6 u.π.openingProof.commitPhaseCommits
  u.π.openingProof.commitPowWitnesses

def entry (i : ℕ) := commit sys extra u.π i (ofP3Digest (u.digest i))

def entries (n : ℕ) := ((List.range n).map u.entry).reverse

def endKey := finish sys extra u.hdr u.π k.val (ofP3Digest (u.digest k.val))

def log := u.endKey :: (u.entries k.val ++ u.head)

theorem pred (i : ℕ) : prev sys extra (u.entry i) = ofP3Digest (u.digest i) :=
  put_prev ..

theorem endPred : prev sys extra u.endKey = ofP3Digest (u.digest k.val) := put_prev ..

theorem at_index {i : ℕ} (hi : i ≤ 32) :
    parent sys extra (u.entry i) = RecoverLoop.key u.T u.d6 u.π.openingProof.commitPhaseCommits
      u.π.openingProof.commitPowWitnesses i := by
  have fit : (RecoverLoop.msg u.π.openingProof.commitPhaseCommits
      u.π.openingProof.commitPowWitnesses i).size ≤ span sys extra - 72 := by
    rw [RecoverLoop.msg_size]
    have h := WireHash.enough sys extra
    change 18037 ≤ span sys extra at h
    omega
  rw [entry,commit,put_parent _ _ _ fit,turn_round (by omega),toP3Digest_ofP3Digest]
  rfl

theorem at_entry {i : ℕ} (hi : i < k.val) :
    parent sys extra (u.entry i) = RecoverLoop.key u.T u.d6 u.π.openingProof.commitPhaseCommits
      u.π.openingProof.commitPowWitnesses i := u.at_index (by omega)

theorem next {i : ℕ} (hi : i < k.val) :
    ofP3Digest (u.digest (i+1)) = u.F (.inl (u.entry i)) := by
  have h := PrefixChain.on_image sys extra (target k) outside G u.F (.inl (u.entry i))
  change u.T (parent sys extra (u.entry i)) = _ at h
  rw [u.at_entry hi] at h
  rw [digest,RecoverLoop.state_next,h,ofP3Digest_toP3Digest]

theorem end_fit : (ending (arities sys u.hdr) u.π).size ≤ span sys extra - 72 := by
  have e := end_size u.f u.shape u.admits.2.1 u.layout.rounds
  rw [u.schedule] at e
  have h : 18037 ≤ span sys extra := WireHash.enough sys extra
  exact e.trans (by omega)

theorem end_parent : parent sys extra u.endKey =
    Physical.Key.absorb (target k) (u.digest k.val) (ending (arities sys u.hdr) u.π) := by
  rw [endKey,finish,put_parent _ _ _ u.end_fit,turn_round (by omega),toP3Digest_ofP3Digest,target]

end Witness
end Cryptix.CertiAkita.V7.Recovery
