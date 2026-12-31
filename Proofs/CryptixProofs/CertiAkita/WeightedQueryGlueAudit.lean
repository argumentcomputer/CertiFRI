import CryptixProofs.CertiAkita.WeightedQueryGlueTerminal

/-!
# The executed weight through every intermediate shift and final fold

These locks cover weight propagation through the M22 suffix. The marker and
the transfer to the full Ix verifier have separate obligations.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Query

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.suffix : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF →
  ℕ → (m : ℕ) → Fin m → Cryptix.CertiFRI.P3.Fp5Model :=
fun full off m i => Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[off + ↑i]!
-/
#guard_msgs (whitespace := lax) in
#print suffix

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.gluedSum : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF →
  Array Cryptix.CertiWHIR.GluedClaim → Cryptix.CertiFRI.P3.Fp5Model :=
fun full gs => ∑ i, Cryptix.CertiAkita.BlindedHop.Weighted.Execution.gluedValue full gs[↑i]
-/
#guard_msgs (whitespace := lax) in
#print gluedSum

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.entryWeight : {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} →
  {point : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
    {em : Cryptix.CertiWHIR.ExtraMaskOpening} →
      {c : Cryptix.CertiWHIR.TwoCursor} →
        {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
          {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
            {root : Cryptix.CertiFRI.P3.Digest64} →
              {ρ γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
                {β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
                  {oods :
                      Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)} →
                    (rd : Round D c t claim root γ ρ) →
                      Keys rd →
                        Cryptix.CertiAkita.BlindedHop.Weighted.Updates →
                          (Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model :=
fun {D} {point} {em} {c} {t} {claim} {root} {ρ γ β ξ} {oods} rd keys u =>
  have w := Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods;
  Cryptix.CertiAkita.BlindedHop.Weighted.Peel.shiftedWeight (u.afterThree w).weight rd.nextOod[0]!.1.toModel
    rd.nextOod[1]!.1.toModel (indices keys.yPow) rd.shiftRand.toModel
-/
#guard_msgs (whitespace := lax) in
#print entryWeight

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.threeFolds : {m : ℕ} →
  Array Cryptix.CertiAkita.BlindedHop.Weighted.EF → Weight (m + 3) → Weight m :=
fun {m} xs w =>
  Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel xs[2]!)
    (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel xs[1]!)
      (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel xs[0]!) w))
-/
#guard_msgs (whitespace := lax) in
#print threeFolds

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.shiftRound : {H : Cryptix.CertiWHIR.WhirHashOracle} →
  {p : Cryptix.CertiWHIR.WhirParams} →
    {γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
      {ρ : Option Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
        {r m : ℕ} →
          {c : Cryptix.CertiWHIR.TwoCursor} →
            {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
              {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
                {root : Cryptix.CertiFRI.P3.Digest64} →
                  {k off : ℕ} →
                    Cryptix.CertiWHIR.Exec.Refines.WhirInterRoundData H p r c t v root γ ρ k off →
                      Weight (m + 3) → Weight m :=
fun {H} {p} {γ} {ρ} {r m} {c} {t} {v} {root} {k off} rd w =>
  Cryptix.CertiWHIR.Qrom.whirWeightShift (threeFolds rd.roundAlphas w) rd.shiftRand.toModel rd.nextOod[0]!.1.toModel
    rd.nextOod[1]!.1.toModel fun i => rd.foldedQueries[↑i]!.1.toModel
-/
#guard_msgs (whitespace := lax) in
#print shiftRound

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.carry : {H : Cryptix.CertiWHIR.WhirHashOracle} →
  {p : Cryptix.CertiWHIR.WhirParams} →
    {γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
      {ρ : Option Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
        {q : ℕ → ℕ} →
          {m r n : ℕ} →
            {c c' : Cryptix.CertiWHIR.TwoCursor} →
              {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger} →
                {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
                  {root root' : Cryptix.CertiFRI.P3.Digest64} →
                    {xs ys : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
                      {gs hs : Array Cryptix.CertiWHIR.GluedClaim} →
                        Cryptix.CertiWHIR.Exec.Refines.WhirInterChain H p γ ρ q r n c t v root xs gs c' t' v' root' ys
                            hs →
                          Weight (m + 3 * n) → Weight m :=
fun {H} {p} {γ} {ρ} {q} {m} x x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 x_13 x_14 x_15 =>
  Cryptix.CertiWHIR.Exec.Refines.WhirInterChain.brecOn (motive :=
    fun x x_16 x_17 x_18 x_19 x_20 x_21 x_22 x_23 x_24 x_25 x_26 x_27 x_28 x_29 => Weight (m + 3 * x_16) → Weight m)
    x_14 carry._f x_15
-/
#guard_msgs (whitespace := lax) in
#print carry

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminalWeight : {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} →
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
    {em : Cryptix.CertiWHIR.ExtraMaskOpening} →
      {c : Cryptix.CertiWHIR.TwoCursor} →
        {t : Cryptix.CertiFRI.P3.V7.V7Challenger} →
          {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
            {root : Cryptix.CertiFRI.P3.Digest64} →
              {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} →
                {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)} →
                  Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods →
                    Weight 8 :=
fun {D} {point targets} {em} {c} {t} {claim} {root} {ρ γ β ξ} {oods} f =>
  threeFolds f.rdFin.roundAlphas
    (carry f.inter (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods))
-/
#guard_msgs (whitespace := lax) in
#print terminalWeight

/--
info: glued_append : ∀ (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF) (gs hs : Array Cryptix.CertiWHIR.GluedClaim),
  gluedSum full (gs ++ hs) = gluedSum full gs + gluedSum full hs
-/
#guard_msgs (whitespace := lax) in
#check @glued_append

/--
info: @glued_result : ∀ {full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {gs : Array Cryptix.CertiWHIR.GluedClaim}
  {base term : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
  Cryptix.CertiWHIR.evalGluedWeight full gs base = some term →
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel term = Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base + gluedSum full gs
-/
#guard_msgs (whitespace := lax) in
#check @glued_result

/--
info: @suffix_cons : ∀ {m : ℕ} (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF) (o : ℕ),
  Fin.cons (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[o]!)
      (Fin.cons (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[o + 1]!)
        (Fin.cons (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[o + 2]!) (suffix full (o + 3) m))) =
    suffix full o (m + 3)
-/
#guard_msgs (whitespace := lax) in
#check @suffix_cons

/--
info: @suffix_fold : ∀ {m : ℕ} (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF) (o : ℕ)
  (w : (Fin (m + 3) → Bool) → Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiWHIR.Multilinear.mleEval
      (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[o + 2]!)
        (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[o + 1]!)
          (Cryptix.CertiWHIR.Multilinear.foldFirst (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel full[o]!) w)))
      (suffix full (o + 3) m) =
    Cryptix.CertiWHIR.Multilinear.mleEval w (suffix full o (m + 3))
-/
#guard_msgs (whitespace := lax) in
#check @suffix_fold

/--
info: @shift_eval : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {p : Cryptix.CertiWHIR.WhirParams} {r : ℕ}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {mask : Option Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {n off m : ℕ} (rd : Cryptix.CertiWHIR.Exec.Refines.WhirInterRoundData H p r c t v root γ mask n off)
  (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF),
  off + m = full.size →
    rd.nextOod.size = 2 →
      rd.foldedQueries.size = n →
        ∀ (w : (Fin m → Bool) → Cryptix.CertiFRI.P3.Fp5Model) (qPts : Fin n → Cryptix.CertiFRI.P3.Fp5Model),
          (∀ (i : Fin n), qPts i = rd.foldedQueries[↑i]!.1.toModel) →
            Cryptix.CertiWHIR.Multilinear.mleEval
                (Cryptix.CertiWHIR.Qrom.whirWeightShift w rd.shiftRand.toModel rd.nextOod[0]!.1.toModel
                  rd.nextOod[1]!.1.toModel qPts)
                (suffix full off m) =
              Cryptix.CertiWHIR.Multilinear.mleEval w (suffix full off m) + gluedSum full rd.gluedAdded
-/
#guard_msgs (whitespace := lax) in
#check @shift_eval

/--
info: @chain_suffix : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {p : Cryptix.CertiWHIR.WhirParams}
  {γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {ρ : Option Cryptix.CertiAkita.BlindedHop.Weighted.EF} {q : ℕ → ℕ}
  {r n : ℕ} {c c' : Cryptix.CertiWHIR.TwoCursor} {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root root' : Cryptix.CertiFRI.P3.Digest64}
  {xs ys : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {gs hs : Array Cryptix.CertiWHIR.GluedClaim}
  (run : Cryptix.CertiWHIR.Exec.Refines.WhirInterChain H p γ ρ q r n c t v root xs gs c' t' v' root' ys hs),
  ∃ rest later, ys = xs ++ rest ∧ hs = gs ++ later
-/
#guard_msgs (whitespace := lax) in
#check @chain_suffix

/--
info: fold_weight : ∀ (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF)
  (u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates) (w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model),
  (∃ a, full = u.alphas ++ a) →
    Cryptix.CertiWHIR.Multilinear.mleEval (u.afterThree w).weight (suffix full 3 20) =
      Cryptix.CertiWHIR.Multilinear.mleEval w (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 full)
-/
#guard_msgs (whitespace := lax) in
#check @fold_weight

/--
info: @first_weight : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods)
  (rd : Round D c t claim root γ ρ) (keys : Keys rd),
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      ∀ (u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates),
        rd.roundAlphas = u.alphas →
          ∀ (rest : Later f rd),
            point.size = 22 →
              oods.size = 2 →
                rd.gluedAdded.size = 125 ∧
                  Cryptix.CertiWHIR.Multilinear.mleEval (entryWeight rd keys u)
                      (suffix (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) 3 20) =
                    f.td.baseW.toModel +
                      gluedSum (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) rd.gluedAdded
-/
#guard_msgs (whitespace := lax) in
#check @first_weight

/--
info: @terminal_remainder : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods)
  (rd : Round D c t claim root γ ρ) (keys : Keys rd),
  Cryptix.CertiAkita.BlindedHop.Weighted.Query.Alignment rd keys →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      ∀ (u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates),
        rd.roundAlphas = u.alphas →
          ∀ (rest : Later f rd),
            point.size = 22 →
              oods.size = 2 →
                ∃ later,
                  f.gluedMid = rd.gluedAdded ++ later ∧
                    f.td.termW.toModel =
                      Cryptix.CertiWHIR.Multilinear.mleEval (entryWeight rd keys u)
                          (suffix (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) 3 20) +
                        gluedSum (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) later
-/
#guard_msgs (whitespace := lax) in
#check @terminal_remainder

/--
info: @three_eval : ∀ {m : ℕ} (xs a rest : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF),
  a.size = 3 →
    ∀ (w : Weight (m + 3)),
      have full := xs ++ a ++ rest;
      Cryptix.CertiWHIR.Multilinear.mleEval (threeFolds a w) (suffix full (xs.size + 3) m) =
        Cryptix.CertiWHIR.Multilinear.mleEval w (suffix full xs.size (m + 3))
-/
#guard_msgs (whitespace := lax) in
#check @three_eval

/--
info: @round_eval : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {p : Cryptix.CertiWHIR.WhirParams}
  {γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {ρ : Option Cryptix.CertiAkita.BlindedHop.Weighted.EF} {r m : ℕ}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64} {k : ℕ},
  p.foldingFactor = 3 →
    p.oodSamples = 2 →
      ∀ (xs : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF)
        (rd : Cryptix.CertiWHIR.Exec.Refines.WhirInterRoundData H p r c t v root γ ρ k (xs.size + p.foldingFactor))
        (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF),
        xs.size + (m + 3) = full.size →
          (∃ rest, full = xs ++ rd.roundAlphas ++ rest) →
            ∀ (w : Weight (m + 3)),
              Cryptix.CertiWHIR.Multilinear.mleEval (shiftRound rd w) (suffix full (xs ++ rd.roundAlphas).size m) =
                Cryptix.CertiWHIR.Multilinear.mleEval w (suffix full xs.size (m + 3)) + gluedSum full rd.gluedAdded
-/
#guard_msgs (whitespace := lax) in
#check @round_eval

/--
info: @propagate : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {p : Cryptix.CertiWHIR.WhirParams}
  {γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {ρ : Option Cryptix.CertiAkita.BlindedHop.Weighted.EF} {q : ℕ → ℕ}
  {r n m : ℕ} {c c' : Cryptix.CertiWHIR.TwoCursor} {t t' : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {v v' : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root root' : Cryptix.CertiFRI.P3.Digest64}
  {xs ys : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {gs hs : Array Cryptix.CertiWHIR.GluedClaim},
  p.foldingFactor = 3 →
    p.oodSamples = 2 →
      ∀ (chain : Cryptix.CertiWHIR.Exec.Refines.WhirInterChain H p γ ρ q r n c t v root xs gs c' t' v' root' ys hs)
        (full : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF),
        xs.size + (m + 3 * n) = full.size →
          (∃ extra, full = ys ++ extra) →
            ∀ (w : Weight (m + 3 * n)),
              Cryptix.CertiWHIR.Multilinear.mleEval (carry chain w) (suffix full ys.size m) =
                Cryptix.CertiWHIR.Multilinear.mleEval w (suffix full xs.size (m + 3 * n)) +
                  (gluedSum full hs - gluedSum full gs)
-/
#guard_msgs (whitespace := lax) in
#check @propagate

/--
info: @middle_eval : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    Cryptix.CertiWHIR.Multilinear.mleEval
        (carry f.inter (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods))
        (suffix (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) f.foldsMid.size 11) =
      Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods)
          (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f)) +
        gluedSum (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) f.gluedMid
-/
#guard_msgs (whitespace := lax) in
#check @middle_eval

/--
info: @terminal_eval : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    Cryptix.CertiWHIR.Multilinear.mleEval (terminalWeight f) (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 8 f.td.tail) =
      Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.weight point em β ξ oods)
          (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f)) +
        gluedSum (Cryptix.CertiAkita.BlindedHop.Weighted.Execution.fullPoint f) f.gluedMid
-/
#guard_msgs (whitespace := lax) in
#check @terminal_eval

/--
info: @terminal_weight_value : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    oods.size = 2 →
      f.td.termW.toModel =
        Cryptix.CertiWHIR.Multilinear.mleEval (terminalWeight f) (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 8 f.td.tail)
-/
#guard_msgs (whitespace := lax) in
#check @terminal_weight_value

/--
info: @terminal_weight_identity : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {point targets : Array Cryptix.CertiAkita.BlindedHop.Weighted.EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {ρ γ β ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {oods : Array (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF)}
  (f : Cryptix.CertiAkita.BlindedHop.Weighted.Execution.M22 D point targets em c t claim root ρ γ β ξ oods),
  point.size = 22 →
    oods.size = 2 →
      f.td.claimFin.toModel =
        Cryptix.CertiWHIR.Multilinear.mleEval (terminalWeight f) (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 8 f.td.tail) *
          Cryptix.CertiWHIR.Multilinear.mleEval
            (Cryptix.CertiWHIR.Exec.Refines.polyTable 8
              (Cryptix.CertiWHIR.Exec.Refines.polyOfArrayExt5 f.rdFin.residual))
            (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 8 f.td.tail)
-/
#guard_msgs (whitespace := lax) in
#check @terminal_weight_identity

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.glued_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glued_append

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.glued_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms glued_result

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.suffix_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms suffix_cons

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.suffix_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms suffix_fold

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.shift_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_eval

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.chain_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_suffix

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.fold_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fold_weight

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.first_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_weight

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminal_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_remainder

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.three_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_eval

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.round_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms round_eval

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.propagate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms propagate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.middle_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms middle_eval

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminal_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_eval

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminal_weight_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_weight_value

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Query.terminal_weight_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_weight_identity
