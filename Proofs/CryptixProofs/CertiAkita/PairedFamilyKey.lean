import Cryptix.CertiAkita.PairedPublic
import CryptixProofs.CertiAkita.PairedFamily

/-!
# The public family's exact BLAKE2b query inputs

The statement label contains the entire 64-byte claim and 256-byte
commitment. A fixed family personalization covers all inputs. The old
16-byte personalization is included in the data as the branch tag.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)

instance Public.statementFinite : Fintype Public.Statement :=
  Fintype.ofInjective (fun st => (st.claim,st.cm.get)) (by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨c,e⟩ := Prod.mk.inj h
    dsimp only at c e
    exact congrArg₂ Public.Statement.mk c (Vector.ext (fun i hi => congrFun e ⟨i,hi⟩)))

namespace Family

def oldKey (k : Pinned.Domain) : ByteArray :=
  (Pinned.framed k).1 ++ (Pinned.framed k).2

theorem oldKey_injective : Function.Injective oldKey := by
  intro a b h
  unfold oldKey at h
  have first := ByteArray.append_inj_left h ((Pinned.domain_size a).trans
    (Pinned.domain_size b).symm)
  rw [first,ByteArray.append_right_inj] at h
  exact Pinned.framed_injective (Prod.ext first h)

theorem oldKey_size (k : Pinned.Domain) : (oldKey k).size ≤ 17717 := by
  rw [oldKey,ByteArray.size_append,Pinned.domain_size]
  cases k with
  | inl k => exact (Nat.add_le_add_left k.input_bound 16).trans (by decide)
  | inr k =>
    change 16 + (Paired.input k).size ≤ _
    rw [Paired.input_size]

def parts : Domain Public.Statement → Public.Statement × Pinned.Domain
  | .inl (st,k) => (st,.inl k)
  | .inr ((st,t),i) => (st,.inr (t,i))

theorem parts_inverse (k : Domain Public.Statement) : address (parts k).1 (parts k).2 = k := by
  rcases k with ⟨_,_⟩ | ⟨⟨_,_⟩,_⟩ <;> rfl

def serialize (k : Domain Public.Statement) : ByteArray :=
  Public.scopeBytes (parts k).1 ++ oldKey (parts k).2

theorem serialize_injective : Function.Injective serialize := by
  intro a b h
  unfold serialize at h
  have first := ByteArray.append_inj_left h ((Public.scope_size _).trans
    (Public.scope_size _).symm)
  rw [first,ByteArray.append_right_inj] at h
  exact (parts_inverse a).symm.trans ((congrArg₂ address (Public.scope_injective first)
    (oldKey_injective h)).trans (parts_inverse b))

theorem serialize_size (k : Domain Public.Statement) : (serialize k).size ≤ 18037 := by
  rw [serialize,ByteArray.size_append,Public.scope_size]
  exact Nat.add_le_add_left (oldKey_size (parts k).2) 320

def concrete : Hash Public.Statement := fun k => hashWithPersonal Public.freshDomain (serialize k)

theorem concrete_air (st : Public.Statement) (k : Key 9) :
    concrete (.inl (st,k)) = Public.raw st k := rfl

theorem concrete_fold (st : Public.Statement) (t : Ticket) (i : Fin 17) :
    concrete (.inr ((st,t),i)) = Public.fold st (t,i) := rfl

end Family
end Cryptix.CertiAkita.OuterAir.Paired
