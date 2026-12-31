import Cryptix.CertiAkita.RootChallenge
import Cryptix.CertiAkita.TerminalVerifier

/-!
# Authenticating the common data for a family of root responses

First check the original one-fold opening and solve the disclosed
terminal. Read a single pair of paths from this table. Check its
canonical digits, public payloads and the native equations for the
original root draw. No additional oracle slot is used at this stage.
-/

namespace Cryptix.CertiAkita.RootBatch

open FoldExtract (Paths Response Small Branch PathOK)

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q)

structure Base (p : Params q) where
  opening : Opening q
  point : Point q
  table : FoldRows.Table p

variable (cm : R q) (r : Point q) (v : Fin q) (cap : Nat)

def statement (a : Opening q) : FoldExtract.Statement q :=
  ⟨cm, a.proof.opening, r, v, cap⟩

def relation (st : FoldExtract.Statement q) (paths : Paths p) (coins : Nat → R q)
    (z : Response p) : Prop :=
  R.dot p.width (R.pair p.setup) (FoldExtract.extend z) =
    R.dot p.count coins (FoldExtract.extend paths.t) ∧
  Source.project p.n st.r.pos (FoldExtract.extend z) =
    R.dot p.count coins (FoldExtract.extend paths.e) ∧
  ∀ j, Small st.cap (z j)

instance (st : FoldExtract.Statement q) (paths : Paths p) (coins : Nat → R q)
    (z : Response p) : Decidable (relation p st paths coins z) := by
  unfold relation
  infer_instance

def half (q : Nat) [NeZero q] : Fin q := Fin.ofNat q ((q+1)/2)

variable (o : Oracle q σ)

/-- These checks deliberately strengthen the original acceptance
predicate. They are not assumptions about what a single sum-check proves. -/
def admissible (a : Opening q) (w : FoldRows.Table p) : Prop :=
  p.count ≤ 256 ∧ half q + half q = 1 ∧ FoldRows.Canonical p w ∧
  PathOK p (statement cm r v cap a) (FoldRows.paths p w) ∧
  relation p (statement cm r v cap a) (FoldRows.paths p w)
    (o.start cm r v a.proof.opening).1 (FoldRows.response p w)

instance (a : Opening q) (w : FoldRows.Table p) :
    Decidable (admissible p cm r v cap o a w) := by
  unfold admissible
  infer_instance

def prepare? (a : Opening q) : Option (Base p) := do
  let t ← TerminalBatch.checkedPoint? p o cm r v a
  let out ← TerminalExtract.autoSolve? (TerminalBatch.terminal p a t)
  let w : FoldRows.Table p := fun i => out.table i.val
  if admissible p cm r v cap o a w then some ⟨a,t,w⟩ else none

def request (b : Base p) : Key p o.tries :=
  (TerminalBatch.key p o.tries cm r v b.opening b.point,pathKey p (FoldRows.paths p b.table))

def nonce {tries : Nat} (key : Key p tries) : Nat := key.1.1.2.2.2.2.2.2.2.val

theorem request_nonce (b : Base p) (valid : b.opening.nonce < o.tries) :
    nonce p (request p cm r v o b) = b.opening.nonce :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_lt valid)

theorem prepared (a : Opening q) (b : Base p) (h : prepare? p cm r v cap o a = some b) :
    b.opening = a ∧ p.verifyOpening o cm r v a = true ∧
    (Params.replay o cm r v a.proof).1.finalPoint = b.point ∧
    (∃ out : TerminalExtract.Opening (TerminalBatch.terminal p a b.point),
      TerminalExtract.WeakOpening (TerminalBatch.terminal p a b.point) out ∧
      b.table = fun i => out.table i.val) ∧
    admissible p cm r v cap o a b.table := by
  unfold prepare? at h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨out,hs,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next ok =>
    cases h
    obtain ⟨verified, replay⟩ := (TerminalBatch.checkedPoint_iff ..).mp ht
    exact ⟨rfl,verified,replay,⟨out,TerminalExtract.solve_sound _ _ _ hs,rfl⟩,ok⟩
  · contradiction

theorem prepared_branch (a : Opening q) (b : Base p) (h : prepare? p cm r v cap o a = some b)
    (c : FoldExtract.Challenge p)
    (signed : (o.start cm r v a.proof.opening).1 = FoldExtract.coeff p c) :
    Branch p (statement cm r v cap a) (FoldRows.paths p b.table) c
      (FoldRows.response p b.table) := by
  obtain ⟨_,_,_,_,_,_,_,auth,root⟩ := prepared p cm r v cap o a b h
  rw [signed] at root
  exact ⟨auth,root⟩

/-- Indexed response tests share the paths already checked in prepare?. -/
def checkAll (b : Base p) {k : Nat} (cs : Fin k → FoldExtract.Challenge p)
    (zs : Fin k → Response p) : Bool :=
  (List.finRange k).all fun i => decide (relation p (statement cm r v cap b.opening)
    (FoldRows.paths p b.table) (FoldExtract.coeff p (cs i)) (zs i))

theorem checkAll_iff (b : Base p) {k : Nat} (cs : Fin k → FoldExtract.Challenge p)
    (zs : Fin k → Response p) (hb : admissible p cm r v cap o b.opening b.table) :
    checkAll p cm r v cap b cs zs = true ↔
      ∀ i, Branch p (statement cm r v cap b.opening) (FoldRows.paths p b.table) (cs i) (zs i) := by
  simp only [checkAll,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  exact forall_congr' fun _ => (and_iff_right hb.2.2.2.1).symm

end Cryptix.CertiAkita.RootBatch
