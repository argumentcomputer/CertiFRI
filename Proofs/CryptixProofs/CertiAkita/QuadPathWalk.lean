import CryptixProofs.CertiAkita.QuadPathPacket

/-!
# Recovering every prefix of the executable sumcheck

A recovered cursor contains the preceding claim and the complete
point in the extension field. The induction keeps the same candidate
comparison throughout, including when a prior digest is repeated.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest_toP3Digest)
open LinkDigest (toDigest)
open LinkPath (Hash)
open QuadHeader (Receipt)
open QuadWire (Header Progress offset round? start)
open QuadRound (Target Cursor Wrong beginAt step)
open QuadField (E model)

def cursor (u : Progress) : Cursor := ⟨u.point.toList.map model,u.claim⟩

def Before (L : Policy) (p : Input) (H : Full) (j : ℕ) (t : Target) (s : Cursor) :=
  recover L (rows H) (keys p H j) (state p H j) = some (t,s)

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
    {h : Header} (ok : Receipt H nv ctx root air wire h)
    {L : Policy} {t : Target} {p : Input} {G : Full} {j : ℕ} {s : Cursor}

theorem starting (selected : L ok.startKey ok.bindKey (toDigest h.state) = some t) :
    Before L (chosen ok) (H ∘ place) 0 t (beginAt t) := by
  have selected' : L (chosen ok).seed (boundKey H (chosen ok)) (d1 H (chosen ok)) = some t := by
    rw [chosen_key,chosen_state]
    exact selected
  change (L (chosen ok).seed (boundKey H (chosen ok)) (d1 H (chosen ok))).map _ = _
  rw [selected']
  rfl

theorem Before.advance {a b r : E} (here : Before L p G j t s)
    (read : parse (message p j (state p G j)) = some (a,b))
    (draw : QuadDraw.draw? (rows G (state p G (j+1)) 0) = some r) :
    Before L p G (j+1) t (step s a b r) := by
  unfold Before at *
  rw [recover_step,here]
  simp only [Option.bind_some,Option.bind_eq_bind,read,draw,Option.pure_def]

def next (H : Hash) (wire : ByteArray) (j : ℕ) (d : Digest64) :=
  (channel H).step d j (slice wire j)

theorem state_step (lt : j < nv) (d : Digest64)
    (prev : state (chosen ok) (H ∘ place) j = toDigest d) :
    state (chosen ok) (H ∘ place) (j+1) = toDigest (next H wire j d) := by
  have hi : j < 32 := by rcases ok.selected with rfl | rfl <;> omega
  have len := slice_size ok.length lt
  rw [state,prev,next,channel_step _ _ _ _ hi len]
  have same : message (chosen ok) j (toDigest d) = ⟨toDigest d,⟨j,hi⟩,slice wire j,len⟩ := by
    have b := message_body ok j lt (toDigest d)
    have idx : Fin.ofNat 32 j = ⟨j,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    have bytes : ((chosen ok).bodies j).val = slice wire j := b
    have eq : (chosen ok).bodies j = ⟨slice wire j,len⟩ := Subtype.ext bytes
    rw [message,idx]
    exact congrArg (fun z : {b : ByteArray // b.size = 68} =>
      (⟨toDigest d,⟨j,hi⟩,z.val,z.property⟩ : Message)) eq
  rw [advance,same]
  exact (ofP3Digest_toP3Digest _).symm

def prefix? (H : Hash) (wire : ByteArray) (h : Header) (j : ℕ) :=
  (List.range j).foldlM (round? (channel H) wire) (start h)

theorem prefix_succ (u : Progress) (run : prefix? H wire h (j+1) = some u) :
    ∃ v a b r, prefix? H wire h j = some v ∧
      QuadField.read? wire (offset j) = some a ∧
      QuadField.read? wire (offset j + 32) = some b ∧
      QuadDraw.draw? ((channel H).draw (next H wire j v.state) 3) = some r ∧
      u = ⟨next H wire j v.state,v.point.push r,QuadWire.update v.claim a b r⟩ := by
  have split : prefix? H wire h (j+1) =
      (prefix? H wire h j).bind (fun v => round? (channel H) wire v j) := by
    simp only [prefix?,List.range_succ,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,
      bind_pure,Option.bind_eq_bind]
  rw [split] at run
  obtain ⟨v,hv,rc⟩ := Option.bind_eq_some_iff.mp run
  simp only [round?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at rc
  obtain ⟨a,ha,b,hb,r,hr,rfl⟩ := rc
  exact ⟨v,a,b,r,hv,ha,hb,hr,rfl⟩

end Cryptix.CertiAkita.QuadPath
