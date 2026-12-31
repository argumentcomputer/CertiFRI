import Cryptix.CertiAkita.OuterV2Table

/-!
# A public LogUp statement with a variable field claim

The input is a canonical quadratic scalar followed by a five-bit
indexed GKR proof. The claimed scalar supplies the last public bus
value. The final node is authenticated by direct evaluation of all
32 fixed groups. No commitment or external opening is required.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Pinned

open Fp128 OuterLogUp

def a : Entry := ⟨3,1,[Ext.embed 2,Ext.embed 3]⟩
def b : Entry := ⟨-2,4,[Ext.embed 6]⟩

def ctx (v : Ext) : Context :=
  ⟨⟨1,2,3,4,5,6,7,8⟩, Ext.embed 12, Ext.u, [a,{b with vals := [v]}]⟩

def entry (m : Int) (j : Nat) : Entry :=
  ⟨m,9+j,[Ext.embed (Fin.ofNat q (j+1))]⟩

def groups : Array (List Entry) :=
  #[[a,entry 1 0],[entry 1 1],[entry 1 2],[entry 1 3],
    [entry 1 4],[entry 1 5],[entry 1 6],[entry 1 7],
    [entry 1 8],[entry 1 9],[entry 1 10],[entry 1 11],
    [entry 1 12],[entry 1 13],[entry 1 14],[entry 1 15],
    [entry (-1) 0],[entry (-1) 1],[entry (-1) 2],[entry (-1) 3],
    [entry (-1) 4],[entry (-1) 5],[entry (-1) 6],[entry (-1) 7],
    [entry (-1) 8],[entry (-1) 9],[entry (-1) 10],[entry (-1) 11],
    [entry (-1) 12],[entry (-1) 13],[entry (-1) 14],[b,entry (-1) 15]]

def body (bs : ByteArray) := bs.extract 32 bs.size

def verifyWith (H : Oracle) (bs : ByteArray) : Bool :=
  if bs.size != 32 + byteSize 5 then false
  else (Ext.read? bs 0).any fun v => verifyTableWith H (ctx v) 5 groups (body bs)

def verify (bs : ByteArray) : Bool := verifyWith Key.blake bs

theorem acceptsWith {bs : ByteArray} {H : Oracle} (h : verifyWith H bs = true) :
    bs.size = 1392 ∧ ∃ v, bs.extract 0 32 = Ext.encode v ∧
      verifyTableWith H (ctx v) 5 groups (body bs) = true := by
  unfold verifyWith at h
  split at h
  · contradiction
  next len =>
    obtain ⟨v,hv,ok⟩ := Option.any_eq_true _ _ |>.mp h
    exact ⟨show bs.size = 32 + byteSize 5 by simpa using len, v,
      (Ext.read_iff _ _ _).mp hv, ok⟩

/-- The deterministic conclusion on the actual input bytes. -/
theorem accepts (bs : ByteArray) (h : verify bs = true) :
    bs.size = 1392 ∧ ∃ v out, bs.extract 0 32 = Ext.encode v ∧
      replay? (ctx v) 5 (body bs) = some out ∧ out.point.length = 5 ∧
      out.node = evaluate out.point (lookup (groups.map (group (ctx v).alpha (ctx v).beta))) := by
  obtain ⟨size,v,header,hv⟩ := acceptsWith h
  obtain ⟨_,_,out,run,eq⟩ := (verifyTable_iff ..).mp hv
  exact ⟨size,v,out,header,run,replay_length run,eq⟩

end Cryptix.CertiAkita.OuterGkr.V2.Pinned
