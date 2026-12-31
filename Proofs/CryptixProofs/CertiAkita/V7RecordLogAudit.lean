import CryptixProofs.CertiAkita.V7RecordLog

/-! Physical row exposures on the original isolated strategy. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Recovery.unrecorded : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.RowLog.Selector →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside choose {W} read w T =>
  Cryptix.CertiAkita.V7.RowLog.exposure sys extra b vk outside choose read Cryptix.CertiAkita.V7.RowLog.InputOutside w
      T ∨
    Cryptix.CertiAkita.V7.RowLog.exposure sys extra b vk outside choose read Cryptix.CertiAkita.V7.RowLog.FriOutside w T
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.unrecorded

/--
info: def Cryptix.CertiAkita.V7.Recovery.exposureScore : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.RowLog.Selector →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                [inst : Fintype W] →
                  ℕ →
                    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
                        Cryptix.CertiAkita.V7.WireHash.Reply W →
                      Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → ℝ :=
fun sys extra b vk outside choose {W} read [Fintype W] Q A h =>
  Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.V7.WireHash.pureInner sys extra Q A h)
    Cryptix.CertiAkita.Qrom.xor Q
    (Cryptix.CertiAkita.V7.Recovery.unrecorded sys extra b vk outside choose
      (read ∘ Cryptix.CertiAkita.Qrom.Local.output))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.exposureScore

/--
info: Cryptix.CertiAkita.V7.Recovery.row_cases : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (choose : Cryptix.CertiAkita.V7.RowLog.Selector) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
  Cryptix.CertiAkita.V7.Recovery.rowFault sys extra b vk outside (Cryptix.CertiAkita.V7.RowLog.interpret choose) read w
      T →
    Cryptix.CertiAkita.V7.Recovery.unrecorded sys extra b vk outside choose read w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.row_cases

/--
info: Cryptix.CertiAkita.V7.Recovery.row_price : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (choose : Cryptix.CertiAkita.V7.RowLog.Selector) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
  Cryptix.CertiAkita.V7.Recovery.rowScore sys extra b vk outside (Cryptix.CertiAkita.V7.RowLog.interpret choose) read Q
      A h ≤
    Cryptix.CertiAkita.V7.Recovery.exposureScore sys extra b vk outside choose read Q A h
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.row_price

/--
info: 'Cryptix.CertiAkita.V7.Recovery.row_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.row_cases

/--
info: 'Cryptix.CertiAkita.V7.Recovery.row_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.row_price
