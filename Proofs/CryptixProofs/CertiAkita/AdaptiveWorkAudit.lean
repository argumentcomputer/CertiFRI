import CryptixProofs.CertiAkita.AdaptiveWork

/-! The adaptive miss bound retains the alignment condition and the work filter. -/

/--
info: @Cryptix.CertiAkita.OuterAir.Work.adaptive_prefix_bound : ∀ {n : ℕ} {W : Type} [inst : Fintype W]
  (ref : Cryptix.CertiAkita.OuterAir.Reference) (ctx : W → Cryptix.CertiAkita.OuterGkr.Context)
  (cm : W → Cryptix.CertiAkita.OuterAir.Commitment) (t : W → Cryptix.CertiAkita.OuterAir.Trace) (pre : W → ByteArray)
  (a : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.OuterAir.Key n) Cryptix.CertiBlake2b.Digest64 W) (q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability a Cryptix.CertiAkita.Qrom.xor q fun w H =>
      Cryptix.CertiAkita.OuterAir.Aligned ref n (ctx w) (cm w) (t w) ∧
        Cryptix.CertiAkita.OuterAir.Miss n (ctx w) (cm w) (t w) (pre w) (Cryptix.CertiAkita.OuterAir.Work.coins H)) ≤
    Cryptix.CertiAkita.OuterAir.AirBudget.amount ({ openingQueries := 0, openingRate := 0 }.information q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Work.adaptive_prefix_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.adaptive_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Work.adaptive_prefix_bound
