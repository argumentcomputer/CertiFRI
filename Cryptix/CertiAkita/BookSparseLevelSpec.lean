import Cryptix.CertiAkita.BookSparseLevel

/-!
# Successful draws match their level

Every output of a successful selective-L2 draw comes from a live
candidate slot. It passes the rank and fixed-point filters. The
unfiltered rows satisfy their exact support and magnitude constraints.
-/

namespace Cryptix.CertiAkita.BookSparse

theorem survived {read : Nat → Option Challenge} {pool i : Nat} {c : Challenge}
    (h : c ∈ survivors read pool i) :
    ∃ j, i ≤ j ∧ j < i+pool ∧ read j = some c := by
  induction pool generalizing i with
  | zero => simp [survivors] at h
  | succ k ih =>
    cases he : read i with
    | none =>
      simp only [survivors,he] at h
      obtain ⟨j,lo,hi,e⟩ := ih h
      exact ⟨j,by omega,by omega,e⟩
    | some x =>
      simp only [survivors,he,List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i,Nat.le_refl _,by omega,he⟩
      obtain ⟨j,lo,hi,e⟩ := ih h
      exact ⟨j,by omega,by omega,e⟩

theorem filtered_valid {bs : ByteArray} {pool count : Nat} {cs : Array Challenge}
    (ok : filtered? bs pool count = some cs) :
    bs.size = poolBytes pool ∧ cs.size = count ∧ ∀ c ∈ cs, strict64 c = true ∧
      ∃ i, i < pool ∧ slot131 bs i / 2^42 < Mixed.rankSpace 11 ∧
        candidate131 (slot131 bs i) = c := by
  simp only [filtered_spec] at ok
  split at ok
  · next h =>
    rw [← Option.some.inj ok]
    refine ⟨h.1,?_,?_⟩
    · rw [List.size_toArray,List.length_take,Nat.min_eq_left h.2]
    intro c hc
    obtain ⟨i,_,hi,he⟩ := survived (List.mem_of_mem_take (List.mem_toArray.mp hc))
    obtain ⟨hr,e,norm⟩ := (accept131_iff _ _).mp he
    exact ⟨norm,i,by omega,hr,e⟩
  · contradiction

def Layout.Admissible (l : Layout) (c : Challenge) : Prop :=
  match l with
  | .units128 => c.Valid nv30
  | .units128x2 => c.Valid nv32
  | .mixed64 _ => c.Valid nv28
  | .selective64 _ _ => strict64 c = true

theorem Layout.read_spec {l : Layout} {bs : ByteArray} {cs : Array Challenge}
    (ok : l.read? bs = some cs) :
    bs.size = l.bytes ∧ cs.size = l.count ∧ ∀ c ∈ cs, l.Admissible c := by
  cases l with
  | units128 =>
    obtain ⟨g,hg,hb,sz,val⟩ := decode_spec (n := 30) (bytes := bs) (cs := cs) ok
    have eq : nv30 = g := Option.some.inj hg
    subst g
    refine ⟨hb,sz,?_⟩
    intro c hc
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hc
    exact val i h
  | units128x2 =>
    obtain ⟨g,hg,hb,sz,val⟩ := decode_spec (n := 32) (bytes := bs) (cs := cs) ok
    have eq : nv32 = g := Option.some.inj hg
    subst g
    refine ⟨hb,sz,?_⟩
    intro c hc
    obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hc
    exact val i h
  | mixed64 k =>
    simp only [Layout.read?] at ok
    split at ok
    · next h =>
      rw [← Option.some.inj ok]
      refine ⟨h,Array.size_ofFn,?_⟩
      intro c hc
      obtain ⟨i,rfl⟩ := Array.mem_ofFn.mp hc
      exact candidate28_valid bs i.val
    · contradiction
  | selective64 count pool =>
    obtain ⟨hb,sz,val⟩ := filtered_valid (bs := bs) (pool := pool) (count := count) (cs := cs) ok
    exact ⟨hb,sz,fun c hc => (val c hc).1⟩

theorem decodeLevel_spec {n level : Nat} {bs : ByteArray} {cs : Array Challenge}
    (ok : decodeLevel? n level bs = some cs) :
    ∃ l, layout? n level = some l ∧ bs.size = l.bytes ∧ cs.size = l.count ∧
      ∀ c ∈ cs, l.Admissible c := by
  cases hl : layout? n level with
  | none => simp [decodeLevel?,hl] at ok
  | some l =>
    have h : l.read? bs = some cs := by simpa [decodeLevel?,hl] using ok
    exact ⟨l,rfl,Layout.read_spec h⟩

end Cryptix.CertiAkita.BookSparse
