import CryptixProofs.CertiAkita.DirectPairReportHash

/-!
# Pair conflicts on the observed arrays

Both observations use the same public input and the uniquely
derived setup. No choice of a different pair is permitted in the
events. The setup and both checked predecessor and opening payloads
remain available in all branches of each report.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F K L)
open Reduction (Header)
open DigitCheck (shape Ranged)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadProduct (encodeRow encodeRow_size)
open QuadSuccessor (Columns RowConflict)
open Fold

def initialData (x : Input) (s : Array F) (h : Header) (cells u : Array F) :=
  h.x = x ∧ Valid x h.cm h.q ∧ commit? x s cells = some h.cm ∧
    Checked (sourceH x.profile u) s h.opening

def childData (x : Input) (s : Array F) (h : Second.Header) (u v : Array F) :=
  h.a = x.profile ∧ h.previous.point.length = Reduction.axes x.profile ∧
    ExtractRegistry.Matches (shape .first x.profile) s 8 h.previous.cm u ∧
    Checked (childH x.profile v) s h.opening ∧ Ranged (shape .second x.profile) v

def initialBad (x : Input) (s : Array F) (h k : Header) (cells u cells' u' : Array F) :=
  QuadSetup.derive? x.profile.capacity = some s ∧
    initialData x s h cells u ∧ initialData x s k cells' u' ∧
      (initialHash x h k ∨ Disagreement x.profile s cells cells' ∨
        QuadSuccessor.Path.Conflict s (sourceH x.profile u) (sourceH x.profile u'))

def childBad (x : Input) (s : Array F) (h k : Second.Header) (u v u' v' : Array F) :=
  QuadSetup.derive? x.profile.capacity = some s ∧
    childData x s h u v ∧ childData x s k u' v' ∧
      (childHash h k ∨ ExtractRegistry.Conflict (shape .first x.profile) s 8 u u' ∨
        NarrowConflict s (childH x.profile v) (childH x.profile v'))

variable {x : Input}

theorem initial_data (a : SourcePair x) : initialData x a.s a.h a.cells a.u := by
  have root := a.root
  have prev := a.prev
  have op := a.op
  rw [a.bound] at root prev op
  exact ⟨a.bound,root,prev,op⟩

theorem child_data (a : CarriedPair x) : childData x a.s a.h a.u a.v := by
  refine ⟨a.bound,?_⟩
  rw [← a.bound]
  exact ⟨a.length,a.prev,a.op,a.range⟩

theorem initial_bad (p q : SourcePair x) (hit : SourceConflict p q) :
    initialBad x p.s p.h q.h p.cells p.u q.cells q.u := by
  have same := Option.some.inj (p.setup.symm.trans q.setup)
  exact ⟨p.setup,initial_data p,by rw [same]; exact initial_data q,
    hit.imp_left (initial_hash p q)⟩

theorem child_bad (p q : CarriedPair x) (hit : CarriedConflict p q) :
    childBad x p.s p.h q.h p.u p.v q.u q.v := by
  have same := Option.some.inj (p.setup.symm.trans q.setup)
  exact ⟨p.setup,child_data p,by rw [same]; exact child_data q,
    hit.imp_left (child_hash p q)⟩

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
