import CryptixProofs.CertiAkita.V7RecoverLoopEquality

/-!
# Zero-difficulty FRI recovery audit

Lock the commitment encoding, chained absorption addresses and
pointwise replay of all folding challenges at their actual counters.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

/--
info: def Cryptix.CertiAkita.V7.RecoverLoop.msg : Array Digest64 → Array Goldilocks → ℕ → ByteArray :=
fun cs _ws i => Physical.bytes [Cryptix.CertiFRI.Observation.digest (cs.getD i default)]
-/
#guard_msgs (whitespace := lax) in
#print RecoverLoop.msg

/--
info: def Cryptix.CertiAkita.V7.RecoverLoop.decode : ByteArray → Option Digest64 :=
fun bs => MainDraw.readZeta? bs
-/
#guard_msgs (whitespace := lax) in
#print RecoverLoop.decode

/--
info: def Cryptix.CertiAkita.V7.RecoverLoop.state : Physical.Hash →
  Digest64 → Array Digest64 → Array Goldilocks → ℕ → Digest64 :=
fun T d cs ws x => Nat.brecOn x (RecoverLoop.state._f T d cs ws)
-/
#guard_msgs (whitespace := lax) in
#print RecoverLoop.state

/--
info: def Cryptix.CertiAkita.V7.RecoverLoop.key : Physical.Hash →
  Digest64 → Array Digest64 → Array Goldilocks → ℕ → Physical.Key :=
fun T d cs ws i => Physical.Key.absorb (7 + i).toUInt64 (RecoverLoop.state T d cs ws i) (RecoverLoop.msg cs ws i)
-/
#guard_msgs (whitespace := lax) in
#print RecoverLoop.key

/--
info: def Cryptix.CertiAkita.V7.RecoverLoop.beta : Physical.Hash → UInt64 → Digest64 → GoldilocksExt5 :=
fun T r d => (Option.map (⇑V7Sample.model.symm) (OpeningDraw.read (LookupDraw.streamAt T r d))).getD 0
-/
#guard_msgs (whitespace := lax) in
#print RecoverLoop.beta

/--
info: def Cryptix.CertiAkita.V7.RecoverLoop.replay : Physical.Hash → (ℕ → Digest64) → ℕ → Array GoldilocksExt5 :=
fun T digests k => Array.ofFn fun i => RecoverLoop.beta T (7 + ↑i).toUInt64 (digests (↑i + 1))
-/
#guard_msgs (whitespace := lax) in
#print RecoverLoop.replay

/--
info: RecoverLoop.msg_size : ∀ (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ), (RecoverLoop.msg cs ws i).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.msg_size

/--
info: RecoverLoop.decode_msg : ∀ (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ),
  RecoverLoop.decode (RecoverLoop.msg cs ws i) = some (cs.getD i default)
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.decode_msg

/--
info: @RecoverLoop.msg_inj : ∀ {cs cs' : Array Digest64} {ws ws' : Array Goldilocks} {i j : ℕ},
  RecoverLoop.msg cs ws i = RecoverLoop.msg cs' ws' j → cs.getD i default = cs'.getD j default
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.msg_inj

/--
info: RecoverLoop.msg_witnesses : ∀ (cs : Array Digest64) (ws ws' : Array Goldilocks) (i : ℕ),
  RecoverLoop.msg cs ws i = RecoverLoop.msg cs ws' i
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.msg_witnesses

/--
info: RecoverLoop.state_next : ∀ (T : Physical.Hash) (d : Digest64) (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ),
  RecoverLoop.state T d cs ws (i + 1) = T (RecoverLoop.key T d cs ws i)
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.state_next

/--
info: RecoverLoop.payload_size : ∀ (T : Physical.Hash) (d : Digest64) (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ),
  (Physical.payload (RecoverLoop.key T d cs ws i)).size = 136
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.payload_size

/--
info: RecoverLoop.advance : ∀ (i : ℕ), (6 + i).toUInt64 + 1 = (7 + i).toUInt64
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.advance

/--
info: RecoverLoop.zero_pow : ∀ (T : Physical.Hash) (s : Physical.State) (a : Goldilocks),
  (Physical.challenger T).checkWitness s 0 a = (s.ok, s)
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.zero_pow

/--
info: @RecoverLoop.phase : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ),
        LookupDraw.Phase T (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).2.2 (6 + k).toUInt64
          (RecoverLoop.state T d cs ws k) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.phase

/--
info: @RecoverLoop.observed : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ),
        LookupDraw.Phase T
          ((Physical.challenger T).observe (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws i s).2.2
            (Cryptix.CertiFRI.Observation.digest (cs.getD i default)))
          (6 + i).toUInt64 (RecoverLoop.state T d cs ws i) (RecoverLoop.msg cs ws i)
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.observed

/--
info: @RecoverLoop.absorb : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (i : ℕ),
        Physical.absorbKey
            ((Physical.challenger T).observe (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws i s).2.2
                (Cryptix.CertiFRI.Observation.digest (cs.getD i default))).inner =
          RecoverLoop.key T d cs ws i
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.absorb

/--
info: @RecoverLoop.pow_ok : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ),
        (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).2.1 = true
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.pow_ok

/--
info: RecoverLoop.size : ∀ (cs : Array Digest64) (ws : Array Goldilocks) (T : Physical.Hash) (s : Physical.State) (k : ℕ),
  (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).1.size = k
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.size

/--
info: @RecoverLoop.read : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ) {i : ℕ},
        i < k →
          OpeningDraw.read (LookupDraw.streamAt T (7 + i).toUInt64 (RecoverLoop.state T d cs ws (i + 1))) =
            some ((Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).1.getD i 0).toModel
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.read

/--
info: @RecoverLoop.round_val : ∀ {i : ℕ}, i < 32 → (7 + i).toUInt64.toNat = 7 + i
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.round_val

/--
info: @RecoverLoop.round_injective : ∀ {i j : ℕ}, i < 32 → j < 32 → (7 + i).toUInt64 = (7 + j).toUInt64 → i = j
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.round_injective

/--
info: RecoverLoop.state_witnesses : ∀ (T : Physical.Hash) (d : Digest64) (cs : Array Digest64) (ws ws' : Array Goldilocks)
  (k : ℕ), RecoverLoop.state T d cs ws k = RecoverLoop.state T d cs ws' k
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.state_witnesses

/--
info: RecoverLoop.witness_invariant : ∀ (T : Physical.Hash) (s : Physical.State) (cs : Array Digest64)
  (ws ws' : Array Goldilocks) (k : ℕ),
  Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s =
    Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws' k s
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.witness_invariant

/--
info: @RecoverLoop.key_inj : ∀ {T U : Physical.Hash} {d d' : Digest64} {cs cs' : Array Digest64} {ws ws' : Array Goldilocks}
  {i j : ℕ},
  i < 32 →
    j < 32 →
      RecoverLoop.key T d cs ws i = RecoverLoop.key U d' cs' ws' j →
        i = j ∧
          RecoverLoop.state T d cs ws i = RecoverLoop.state U d' cs' ws' j ∧ cs.getD i default = cs'.getD j default
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.key_inj

/--
info: @RecoverLoop.commitments_eq : ∀ {cs cs' : Array Digest64} {ws ws' : Array Goldilocks} {k : ℕ},
  cs.size = k → cs'.size = k → (∀ i < k, RecoverLoop.msg cs ws i = RecoverLoop.msg cs' ws' i) → cs = cs'
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.commitments_eq

/--
info: @RecoverLoop.get : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ) {i : ℕ},
        i < k →
          RecoverLoop.beta T (7 + i).toUInt64 (RecoverLoop.state T d cs ws (i + 1)) =
            (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).1.getD i 0
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.get

/--
info: @RecoverLoop.replay_eq : ∀ {T : Physical.Hash} {s : Physical.State} {d : Digest64},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ∀ (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ),
        RecoverLoop.replay T (RecoverLoop.state T d cs ws) k =
          (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).1
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.replay_eq

/--
info: @RecoverLoop.betas_eq : ∀ {T U : Physical.Hash} {s s' : Physical.State} {d d' : Digest64} {cs cs' : Array Digest64}
  {ws ws' : Array Goldilocks} {k : ℕ},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ¬Physical.Aborted U →
        LookupDraw.Phase U s' 6 d' ByteArray.empty →
          (∀ i < k,
              LookupDraw.streamAt T (7 + i).toUInt64 (RecoverLoop.state T d cs ws (i + 1)) =
                LookupDraw.streamAt U (7 + i).toUInt64 (RecoverLoop.state U d' cs' ws' (i + 1))) →
            (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).1 =
              (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger U) 0 cs' ws' k s').1
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.betas_eq

/--
info: @RecoverLoop.betas_of_counters : ∀ {T U : Physical.Hash} {s s' : Physical.State} {d d' : Digest64}
  {cs cs' : Array Digest64} {ws ws' : Array Goldilocks} {k : ℕ},
  ¬Physical.Aborted T →
    LookupDraw.Phase T s 6 d ByteArray.empty →
      ¬Physical.Aborted U →
        LookupDraw.Phase U s' 6 d' ByteArray.empty →
          (∀ i < k, RecoverLoop.state T d cs ws (i + 1) = RecoverLoop.state U d' cs' ws' (i + 1)) →
            (∀ i < k,
                ∀ (j : Fin 41),
                  T (Physical.Key.squeeze (7 + i).toUInt64 (RecoverLoop.state T d cs ws (i + 1)) (↑j).toUInt64) =
                    U (Physical.Key.squeeze (7 + i).toUInt64 (RecoverLoop.state T d cs ws (i + 1)) (↑j).toUInt64)) →
              (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger T) 0 cs ws k s).1 =
                (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger U) 0 cs' ws' k s').1
-/
#guard_msgs (whitespace := lax) in
#check @RecoverLoop.betas_of_counters

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.msg_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.msg_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.decode_msg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.decode_msg

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.msg_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.msg_inj

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.msg_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.msg_witnesses

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.state_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.state_next

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.payload_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.payload_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.advance

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.zero_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.zero_pow

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.phase

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.observed

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.absorb

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.pow_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.pow_ok

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.size

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.read

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.round_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.round_val

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.round_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.round_injective

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.state_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.state_witnesses

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.witness_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.witness_invariant

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.key_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.key_inj

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.commitments_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.commitments_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.get

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.replay_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.replay_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.betas_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.betas_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverLoop.betas_of_counters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RecoverLoop.betas_of_counters
