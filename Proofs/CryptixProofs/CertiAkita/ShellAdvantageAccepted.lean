import CryptixProofs.CertiAkita.ShellAdvantageClient

/-!
# The extracted source explains the measured anchor packet

A successful source output opens every public image. Folding that
source at the original window yields exactly the bounded reply in
the original packet. Uniqueness is for a common explanation of the
recorded replies. Different valid transcripts can have different
openings, subject to the separate signed-witness alternative.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellAdvantage

open ShellJoint Fp128.UnitShell

variable {p : Plan} {B W : Type} [Fintype W]
  (F : Family p B W) (v : Site p) (L : ShellJoint.Layout (F.rows v))
  (H : ShellTicket.Table p) (w : Packet p W) (z : Neighbors F v)

def recorded :=
  (F.indexed.process v L (log F v H w z)).run (ShellTicket.keys p H)

def original : Recover.Columns (atSite p v) (F.rows v).h (L.depth * L.width) :=
  L.shape ▸ reply F v w

def transcript := L.view (entry ∘ log F v H w z)

theorem anchor_eq (i : Fin (F.rows v).m) :
    ((transcript F v L H w z) i).window (F.indexed.base H v) i false = F.indexed.base H v ∧
    ((transcript F v L H w z) i).value false = original F v L w := by
  have aux (n : ℕ) (e : (F.rows v).n = n) :
      let t := (e ▸ (entry ∘ log F v H w z) :
        Transcript (atSite p v) (F.rows v).h (F.rows v).m n)
      (t i).window (F.indexed.base H v) i false = F.indexed.base H v ∧
      (t i).value false = (e ▸ reply F v w : Recover.Columns (atSite p v) (F.rows v).h n) := by
    cases e
    exact ⟨to_base F v H i,rfl⟩
  exact aux _ L.shape

/-- Include the original verifier event and the whole-window
prediction alongside the checked public images. -/
theorem source_spec (live : 0 < (F.rows v).m) {R : ℕ} (nz : mass F v H R w z ≠ 0)
    {x : Grid (atSite p v) (F.rows v).h (F.rows v).m L.width}
    (out : (recorded F v L H w z).1 = some x) :
    let t := transcript F v L H w z
    let ds := F.indexed.base H v
    let y := encode L.radius L.depth x
    F.parent (F.packet w.2.2) = v ∧ F.accepts w.2.2 H ∧
      Recover.publicImages L.matrix y = (F.rows v).images ∧
      Recover.fold (atSite p v) (F.rows v).h ds y = original F v L w ∧
      Matches ds t y ∧
      ∀ other, Opens L.radius L.depth L.matrix (F.rows v).images ds t other → x = other := by
  have start := (F.selected v live w.2.2 H).mp (accepted F v H (support F v H nz).1)
  have eq := F.indexed.run v L (log F v H w z) H
  have someX : F.indexed.output v L H (log F v H w z) = some x :=
    (congrArg Prod.fst eq).symm.trans out
  obtain ⟨⟨images,matched⟩,uniq⟩ := F.indexed.exact_source v L someX
  refine ⟨start.1,start.2,images,?_,matched,uniq⟩
  let i : Fin (F.rows v).m := ⟨0,live⟩
  have h : predicts (F.indexed.base H v) (transcript F v L H w z)
      (encode L.radius L.depth x) i false = (transcript F v L H w z i).value false :=
    matched i false
  obtain ⟨dsEq,replyEq⟩ := anchor_eq F v L H w z i
  have h' : Recover.fold (atSite p v) (F.rows v).h
      ((transcript F v L H w z i).window (F.indexed.base H v) i false)
      (encode L.radius L.depth x) = (transcript F v L H w z i).value false := h
  rw [dsEq,replyEq] at h'
  exact h'

end Cryptix.CertiAkita.Shallow.ShellAdvantage
