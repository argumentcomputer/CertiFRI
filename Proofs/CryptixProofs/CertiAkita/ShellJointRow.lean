import CryptixProofs.CertiAkita.ShellJointClient

/-!
# From a single bounded row check to all indexed selectors

The packet chooses the parent. Its reply for that parent is the same
for every choice of measured coordinate. The original verifier runs
one ordinary row check at index zero. On a nonempty parent its event
is exactly the all-selector event at the parent it chose.

A public list of permitted parents can be checked by the extra test.
Its scope must be fixed independently of the oracle. This covers all
packets on every refreshed oracle, including alternative outputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128.UnitShell.Bind (boundedCheck)
open ShellTicket ShellCost
open scoped Classical

structure Family (p : Plan) (B W : Type) [Fintype W] where
  rows : ∀ v, Rows (atSite p v)
  limits : Site p → ℕ
  parent : B → Site p
  extra : B → ScalarProgram p Bool
  response : ∀ v, B → (rows v).Value
  packet : W → B
  prover : Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W
  Q : ℕ
  Nv : ℕ
  restore : Bool

namespace Family

variable {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)

def indexed : Machine p B W where
  rows := F.rows
  limits := F.limits
  choose i b := (F.parent b,i)
  extra := F.extra
  value x := F.response x.1
  packet := F.packet
  prover := F.prover
  Q := F.Q
  Nv := F.Nv
  restore := F.restore

def ordinary :=
  rowCheck p F.rows F.limits (fun b => (F.parent b,0)) F.extra (fun x => F.response x.1)

def accepts (w : W) (H : ShellTicket.Table p) :=
  predicate F.ordinary (F.packet w) (keys p H)

def success := Qrom.probability F.prover Qrom.xor F.Q F.accepts

def valid (v : Site p) (w : W) (H : ShellTicket.Table p) :=
  let s := F.rows v
  predicate F.extra (F.packet w) (keys p H) ∧
    boundedCheck (atSite p v) s.h (F.limits v) s.A s.images
      (window p (keys p H) v s.fit) (F.response v (F.packet w)) = true

theorem ordinary_iff (w : W) (H : ShellTicket.Table p) :
    F.accepts w H ↔
      0 < (F.rows (F.parent (F.packet w))).m ∧ F.valid (F.parent (F.packet w)) w H := by
  rw [accepts,ordinary,restricted_eq]
  simp only [restricted,checked,checks,valid,boundedCheck,Bool.and_eq_true,Fin.val_zero]
  exact ⟨fun ⟨⟨more,small⟩,live,row⟩ => ⟨live,more,small,row⟩,
    fun ⟨live,more,small,row⟩ => ⟨⟨more,small⟩,live,row⟩⟩

/-- All coordinate selectors are tested on one and the same original
packet. The prover need not know the index used by a trial. -/
theorem selected (v : Site p) (live : 0 < (F.rows v).m) (w : W) (H : ShellTicket.Table p) :
    F.indexed.event v w H ↔ F.parent (F.packet w) = v ∧ F.accepts w H := by
  rw [Machine.event_iff,F.ordinary_iff]
  constructor
  · intro all
    have first := all ⟨0,live⟩
    have chosen : F.parent (F.packet w) = v := (Prod.mk.inj first.1).1
    refine ⟨chosen,?_⟩
    rw [chosen]
    exact ⟨live,first.2⟩
  · rintro ⟨chosen,_,ok⟩ i
    rw [chosen] at ok
    exact ⟨Prod.ext chosen rfl,ok⟩

def Eligible (S : Finset (Site p)) :=
  ∀ b G, predicate F.extra b G → F.parent b ∈ S

def restrict (S : Finset (Site p)) : Family p B W :=
  {F with extra := fun b => if F.parent b ∈ S then F.extra b else .pure false}

theorem restricted_eligible (S : Finset (Site p)) : (F.restrict S).Eligible S := by
  intro b G h
  change F.parent b ∈ S
  by_contra outside
  simp only [predicate,restrict,ite_eq_right outside,Cryptix.CertiFRI.Oracle.OracleComp.run_pure,
    Bool.false_eq_true] at h

theorem restrict_iff (S : Finset (Site p)) (w : W) (H : ShellTicket.Table p) :
    (F.restrict S).accepts w H ↔ F.parent (F.packet w) ∈ S ∧ F.accepts w H := by
  rw [ordinary_iff,ordinary_iff]
  by_cases inside : F.parent (F.packet w) ∈ S
  · simp only [valid,restrict,predicate,ite_eq_left inside,and_iff_right inside]
  · simp only [valid,restrict,predicate,ite_false,
      Cryptix.CertiFRI.Oracle.OracleComp.run_pure,inside,Bool.false_eq_true,false_and,and_false]

theorem indexed_cost {n k : ℕ} (budget : ∀ b, (F.extra b).QueryBound n)
    (width : ∀ v, (F.rows v).m ≤ k) (ok : n + k ≤ F.Nv) : F.indexed.Budget :=
  fun _ b => (rowCheck_budget p F.rows F.limits _ F.extra
    (fun x => F.response x.1) budget width b).mono ok

theorem restricted_cost (S : Finset (Site p)) {n k : ℕ}
    (budget : ∀ b, (F.extra b).QueryBound n) (width : ∀ v, (F.rows v).m ≤ k)
    (ok : n + k ≤ F.Nv) : (F.restrict S).indexed.Budget := by
  refine (F.restrict S).indexed_cost (n := n) ?_ width ok
  intro b
  dsimp only [restrict]
  split
  · exact budget b
  · exact Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure ..

theorem eligible_lane {S : Finset (Site p)} (eligible : F.Eligible S)
    (i : Fin (2^64)) (H : ShellTicket.Table p) (x : Lane p)
    (hit : ∃ d b, pass p (F.indexed.choose i) (predicate (F.indexed.test i)) H x d b) :
    x.1 ∈ S ∧ x.2 = i := by
  obtain ⟨d,b,eq,ok⟩ := hit
  rw [←eq]
  rw [Machine.test,restricted_eq] at ok
  exact ⟨eligible b _ ok.1.1,rfl⟩

end Family
end Cryptix.CertiAkita.Shallow.ShellJoint
