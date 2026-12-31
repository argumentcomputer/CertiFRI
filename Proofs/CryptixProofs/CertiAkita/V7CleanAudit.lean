import CryptixProofs.CertiAkita.V7Clean

/-!
# Compiled v7 acceptance congruence locks

The exact logical outcome starts at an empty log. The only oracle
agreement required is on answers in the recorded compiled trace.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.Sponge.cleanProgram : (sys : System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiFRI.P3.Digest64 → Sponge.Attempt → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Sponge.Y sys) Bool :=
fun sys b init a =>
  (Sponge.bridge sys b).compileComp (Sponge.encode sys b)
    (Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b.toBounds true a)
-/
#guard_msgs (whitespace := lax) in
#print Sponge.cleanProgram

/--
info: @Sponge.compiled_outcome : ∀ {F E D K U V α : Type} [inst : Field K] [inst_1 : Inhabited D] [inst_2 : DecidableEq F]
  [inst_3 : DecidableEq E] [inst_4 : DecidableEq K] [inst_5 : DecidableEq D] {nr ns w : ℕ}
  (br : Cryptix.CertiFRI.Qrom.SpongeDbBridge F E D K nr ns w U V)
  (enc :
    Cryptix.CertiFRI.Oracle.SpongeQuery (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg F E D) D
        (Cryptix.CertiFRI.Oracle.HashQuery K D) →
      Option U)
  (H : U → V) (c : Cryptix.CertiFRI.Oracle.OracleComp (Cryptix.CertiFRI.Exec.Stark.STAnsSponge F E D K nr ns w) α),
  Cryptix.CertiFRI.Qrom.CompInDomain enc c (br.oracleOf enc H) →
    ∃ l,
      c.Outcome [] (Cryptix.CertiFRI.Oracle.OracleComp.run (br.oracleOf enc H) c) l ∧
        ∀
          (q :
            Cryptix.CertiFRI.Oracle.SpongeQuery (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg F E D) D
              (Cryptix.CertiFRI.Oracle.HashQuery K D))
          (a : Cryptix.CertiFRI.Exec.Stark.STAnsSponge F E D K nr ns w q),
          List.dlookup q l = some a →
            br.oracleOf enc H q = a ∧
              ∃ x, enc q = some x ∧ (x, H x) ∈ Cryptix.CertiAkita.OracleReplay.trace H (br.compileComp enc c)
-/
#guard_msgs (whitespace := lax) in
#check @Sponge.compiled_outcome

/--
info: Sponge.cleanProgram_bound : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64) (a : Sponge.Attempt),
  (Sponge.cleanProgram sys b init a).QueryBound (Sponge.calls sys b)
-/
#guard_msgs (whitespace := lax) in
#check @Sponge.cleanProgram_bound

/--
info: Sponge.clean_outcome : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Sponge.Attempt} {H : Sponge.X sys b → Sponge.Y sys},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
        Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              sys true (Sponge.oracle sys b H) a =
            true →
          have c :=
            Cryptix.CertiFRI.Qrom.batchComp init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b.toBounds true a;
          ∃ l,
            c.Outcome [] (Cryptix.CertiFRI.Oracle.OracleComp.run (Sponge.oracle sys b H) c) l ∧
              ∀
                (q :
                  Cryptix.CertiFRI.Oracle.SpongeQuery
                    (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                      Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
                    Cryptix.CertiFRI.P3.Digest64
                    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64))
                (v :
                  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                    Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32
                    (sys.fri.numQueries + 1) 32 q),
                List.dlookup q l = some v →
                  Sponge.oracle sys b H q = v ∧
                    ∃ x,
                      Sponge.encode sys b q = some x ∧
                        (x, H x) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Sponge.cleanProgram sys b init a)
-/
#guard_msgs (whitespace := lax) in
#check @Sponge.clean_outcome

/--
info: Sponge.accept_congr : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Sponge.Attempt} {H G : Sponge.X sys b → Sponge.Y sys},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      (∀ c ∈ sys.circuits.toList, 0 < c.mainWidth) →
        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
          Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                sys true (Sponge.oracle sys b H) a =
              true →
            (∀ (x : Sponge.X sys b) (y : Sponge.Y sys),
                (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Sponge.cleanProgram sys b init a) → G x = y) →
              Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init
                  Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys true (Sponge.oracle sys b G) a =
                true
-/
#guard_msgs (whitespace := lax) in
#check @Sponge.accept_congr

/--
info: Sponge.forged_congr : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {a : Sponge.Attempt} {H G : Sponge.X sys b → Sponge.Y sys},
  0 < sys.fri.maxLogArity →
    Cryptix.CertiFRI.Stark.System.FixedOk sys →
      (∀ c ∈ sys.circuits.toList, 0 < c.mainWidth) →
        Sponge.forged sys b init a H →
          (∀ (x : Sponge.X sys b) (y : Sponge.Y sys),
              (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Sponge.cleanProgram sys b init a) → G x = y) →
            Sponge.forged sys b init a G
-/
#guard_msgs (whitespace := lax) in
#check @Sponge.forged_congr

/--
info: 'Cryptix.CertiAkita.V7.Sponge.compiled_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sponge.compiled_outcome

/--
info: 'Cryptix.CertiAkita.V7.Sponge.cleanProgram_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sponge.cleanProgram_bound

/--
info: 'Cryptix.CertiAkita.V7.Sponge.clean_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sponge.clean_outcome

/--
info: 'Cryptix.CertiAkita.V7.Sponge.accept_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sponge.accept_congr

/--
info: 'Cryptix.CertiAkita.V7.Sponge.forged_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sponge.forged_congr
