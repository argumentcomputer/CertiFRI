import Cryptix.CertiAkita.PairedWire

/-!
# Paired verifier for the periodic public multiplication statement

The compact profile accepts only constant-per-block D partials. Both
response checks still execute. The general paired client accepts the
dense form subject to the byte cap and has a separate security statement.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned

open Fp128
open Fp128.QuadraticRoot (Point)

def compactInput (b : ByteArray) : Bool :=
  if b.size ≥ 100000 then false
  else (decode? b).any fun o => FirstFold.compact o.first.partials

def verify (b : ByteArray) : Bool :=
  compactInput b && Paired.verify b

theorem compact_iff (b : ByteArray) :
    compactInput b = true ↔
      ∃ o, decode? b = some o ∧ FirstFold.compact o.first.partials = true := by
  rw [compactInput,← Option.any_eq_true]
  split
  · next limit => simp [decode?,limit]
  · rfl

theorem accepts (b : ByteArray) (ok : verify b = true) :
    b.size < 100000 ∧ ∃ (s : FirstFold.Setup) (o : Proof) (r : Request) (p : Point),
      setup? seed = some s ∧ Fits o ∧ encode o = b ∧ FirstFold.compact o.first.partials = true ∧
      Work.request? 9 Example.context Example.commitment o.pre = some r ∧ r.point = p.coords ∧
      checkAt blake s Example.commitment r p o = true := by
  obtain ⟨short,yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨o,read,form⟩ := (compact_iff b).mp short
  obtain ⟨fits,bytes⟩ := (decode_iff ..).mp read
  unfold Paired.verify at yes
  split at yes
  · cases yes
  next limit =>
    obtain ⟨s,hs,exec⟩ := Option.any_eq_true _ _ |>.mp yes
    rw [verifyWith,read] at exec
    change (Work.request? 9 Example.context Example.commitment o.pre).any _ = true at exec
    obtain ⟨r,hr,point⟩ := Option.any_eq_true _ _ |>.mp exec
    obtain ⟨p,hp,checked⟩ := Option.any_eq_true _ _ |>.mp point
    exact ⟨Nat.lt_of_not_ge limit,s,o,r,p,hs,fits,bytes,form,hr,
      (Point.ofCoords_iff ..).mp hp,checked⟩

end Cryptix.CertiAkita.OuterAir.Paired.Pinned
