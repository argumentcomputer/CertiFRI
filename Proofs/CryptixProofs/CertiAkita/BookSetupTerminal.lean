import CryptixProofs.CertiAkita.BookSetupOrder

/-!
# The first sixteen pages of the public setup

Both large setups contain this complete prefix. The explicit equality
check against the terminal reader binds its actual result to these
pages. Successful setup derivation excludes equality through joint
failure of the two readers.
-/

namespace Cryptix.CertiAkita.BookSetup

open Fp128 (F)
open BookWire (Profile)

attribute [local irreducible] fields Fp128.setup?

theorem small_iff (out : Array F) (s : Vector F 65536) :
    small? out = some s ↔ out.extract 0 65536 = s.toArray := by
  dsimp only [small?]
  split
  · rw [Option.some.injEq,← Vector.toArray_inj]
  · next short =>
    exact iff_of_false (by simp)
      (fun eq => short ((congrArg Array.size eq).trans s.size_toArray))

theorem small_eq {p : Profile} {out : Array F} (h : derive? p = some out) :
    ∃ s, small? out = some s ∧ out.extract 0 65536 = s.toArray ∧
      s.toArray.toList = fields 16 := by
  obtain ⟨ready,order⟩ := (derive_iff ..).mp h
  have cut : (out.extract 0 65536).toList = fields 16 := by
    rw [Array.toList_extract,List.extract_eq_take_drop,List.drop_zero,Nat.sub_zero,order]
    exact fields_take ready (enough p)
  have len : (out.extract 0 65536).size = 65536 := by
    rw [← Array.length_toList,cut,fields_length (ready.mono (enough p))]
  exact ⟨⟨out.extract 0 65536,len⟩,(small_iff ..).mpr rfl,rfl,cut⟩

theorem small_setup {p : Profile} {out : Array F} (h : derive? p = some out)
    (bound : small? out = Fp128.setup? Fp128.seed) :
    ∃ s, Fp128.setup? Fp128.seed = some s ∧ out.extract 0 65536 = s.toArray ∧
      s.toArray.toList = fields 16 := by
  obtain ⟨s,taken,cut,order⟩ := small_eq h
  exact ⟨s,bound.symm.trans taken,cut,order⟩

end Cryptix.CertiAkita.BookSetup
