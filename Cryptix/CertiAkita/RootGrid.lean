import Cryptix.CertiAkita.RootProver

/-!
# Exact source evaluation table from an honest public root packet

For each pair of coefficients, decode the corresponding base-four
digit run of the recovered block. The relation checked during extraction
guarantees sufficient digit width. These equalities cover precisely the
source grid, leaving the input function unconstrained outside it.
-/

namespace Cryptix.CertiAkita.RootBatch

variable {q : Nat} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (f : Nat → Fin q)

private theorem decode_grid (src : FoldExtract.Opening p) (hc : p.Covers)
    (digits : ∀ i : Fin p.count, ∀ j : Fin p.width,
      src.source i j = Source.block p.n f i.val j.val) :
    ∀ i < 2^(p.vars+2), src.table i = f i := by
  intro i hi
  let j := i / 2
  let b := j / 2
  have hb : b < p.count := by
    rw [Nat.pow_succ, Nat.pow_succ] at hi
    unfold b j Params.count
    omega
  have block (d : Nat) (hd : d < p.width) : src.block b d = Source.block p.n f b d := by
    simp only [FoldExtract.Opening.block, FoldExtract.extend, hb, hd, ↓reduceDIte]
    exact digits ⟨b,hb⟩ ⟨d,hd⟩
  let word := if j % 2 = 0 then R.decode 4 p.n (src.block b)
    else R.decode 4 p.n (fun d => src.block b (d+p.n))
  have pair : word = R.pair f j := by
    unfold word
    split
    · refine Eq.trans (R.decode_congr 4 p.n ?_) (R.decode_four p.n _ hc.1)
      intro d hd
      rw [block d (by unfold Params.width; omega)]
      simp [Source.block, hd, show 2*b = j by unfold b; omega]
    · refine Eq.trans (R.decode_congr 4 p.n ?_) (R.decode_four p.n _ hc.1)
      intro d hd
      rw [block (d+p.n) (by unfold Params.width; omega)]
      simp [Source.block, show ¬d+p.n < p.n by omega, show 2*b+1 = j by unfold b; omega]
  change (if i % 2 = 0 then word.re else word.im) = f i
  rw [pair]
  split
  · exact congrArg f (show 2*j = i by unfold j; omega)
  · exact congrArg f (show 2*j+1 = i by unfold j; omega)

/-- Successful augmentation and recovery disclose every original entry,
including both positions and both coefficients of each source block. -/
theorem original_table (r : Point q) (cap k : Nat) (G : Draw p o.tries k)
    (bytes out : ByteArray) (res : Result p)
    (h : augment? p o f r cap k G bytes = some out)
    (ext : extract? p o (p.commit f) r (Params.value f r) cap k G out = some res) :
    ∀ i < 2^(p.vars+2), res.source.table i = f i := by
  have valid := extract_sound p o (p.commit f) r (Params.value f r) cap k G out ext
  exact decode_grid p f res.source valid.weak.1.2.1
    (original_digits p o f r cap k G bytes out res h ext)

end Cryptix.CertiAkita.RootBatch
