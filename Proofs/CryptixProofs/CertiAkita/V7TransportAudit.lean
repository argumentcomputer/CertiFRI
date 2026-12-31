import CryptixProofs.CertiAkita.V7Guard
import CryptixProofs.CertiAkita.V7Profile
import Cryptix.CertiAkita.V7Transport

/-!
# Locks for the v7 batch verifier, header checks and degree restrictions
-/

open Cryptix.CertiAkita

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.V7Transport.Map {S T F E D : Type} (a : Cryptix.CertiFRI.Challenger S F E D)
  (b : Cryptix.CertiFRI.Challenger T F E D) (f : S → T) : Prop
number of parameters: 8
fields:
  Cryptix.CertiAkita.V7Transport.Map.absorb : ∀ (s : S) (o : Cryptix.CertiFRI.Observation F E D),
      b.observe (f s) o = f (a.observe s o)
  Cryptix.CertiAkita.V7Transport.Map.ext : ∀ (s : S), b.sampleExt (f s) = ((a.sampleExt s).1, f (a.sampleExt s).2)
  Cryptix.CertiAkita.V7Transport.Map.bits : ∀ (s : S) (n : ℕ),
      b.sampleBits (f s) n = ((a.sampleBits s n).1, f (a.sampleBits s n).2)
  Cryptix.CertiAkita.V7Transport.Map.valid : ∀ (s : S), b.ok (f s) = a.ok s
constructor:
  Cryptix.CertiAkita.V7Transport.Map.mk {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
    {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T}
    (absorb : ∀ (s : S) (o : Cryptix.CertiFRI.Observation F E D), b.observe (f s) o = f (a.observe s o))
    (ext : ∀ (s : S), b.sampleExt (f s) = ((a.sampleExt s).1, f (a.sampleExt s).2))
    (bits : ∀ (s : S) (n : ℕ), b.sampleBits (f s) n = ((a.sampleBits s n).1, f (a.sampleBits s n).2))
    (valid : ∀ (s : S), b.ok (f s) = a.ok s) : V7Transport.Map a b f
-/
#guard_msgs (whitespace := lax) in
#print V7Transport.Map

/--
info: def Cryptix.CertiAkita.V7Guard.count : ByteArray → Bool :=
fun body => body.extract 0 8 == { data := (Cryptix.CertiFRI.P3.Wire.encU64 1).toArray }
-/
#guard_msgs (whitespace := lax) in
#print V7Guard.count

/--
info: def Cryptix.CertiAkita.V7Guard.active : ByteArray → ℕ → Bool :=
fun body i => body.data[16 + i]? == some 1
-/
#guard_msgs (whitespace := lax) in
#print V7Guard.active

/--
info: def Cryptix.CertiAkita.V7Guard.mask : ℕ → (ℕ → Bool) → ByteArray → Bool :=
fun n required body =>
  body.extract 8 16 == { data := (Cryptix.CertiFRI.P3.Wire.encU64 n).toArray } &&
    (List.range n).all fun i => V7Guard.active body i || !required i
-/
#guard_msgs (whitespace := lax) in
#print V7Guard.mask

/--
info: def Cryptix.CertiAkita.V7Guard.eligible : {F D : Type} → Cryptix.CertiFRI.Stark.System F D → ByteArray → Bool :=
fun {F D} sys body =>
  V7Guard.count body && V7Guard.mask sys.circuits.size (Cryptix.CertiFRI.Stark.Admissible.hasFixed sys) body
-/
#guard_msgs (whitespace := lax) in
#print V7Guard.eligible

/--
info: def Cryptix.CertiAkita.V7Guard.Layout : ByteArray → Array Bool → Prop :=
fun body v =>
  ∃ t,
    body.data.toList =
      Cryptix.CertiFRI.P3.Wire.encU64 1 ++
        (Cryptix.CertiFRI.P3.Wire.encU64 v.size ++ (List.map V7Guard.flag v.toList ++ t))
-/
#guard_msgs (whitespace := lax) in
#print V7Guard.Layout

/--
info: def Cryptix.CertiAkita.V7Degree.reduce : {F D : Type} →
  Cryptix.CertiFRI.Stark.System F D → ℕ → Cryptix.CertiFRI.Stark.System F D :=
fun {F D} sys d =>
  { circuits := sys.circuits, preprocessedCommit := sys.preprocessedCommit,
    preprocessedIndices := sys.preprocessedIndices, fri := sys.fri, maxLogDegree := d }
-/
#guard_msgs (whitespace := lax) in
#print V7Degree.reduce

/--
info: def Cryptix.CertiAkita.V7Degree.shardDegree : {F E D P R : Type} →
  Cryptix.CertiFRI.Stark.System F D → Cryptix.CertiFRI.Stark.Proof F E D P R → ℕ :=
fun {F E D P R} sys proof =>
  List.foldr max 0
    (List.map
      (fun x =>
        match x with
        | (ci, pos) => V7Degree.rowDegree sys proof ci pos)
      (Cryptix.CertiFRI.Stark.activeIndices proof.active).zipIdx)
-/
#guard_msgs (whitespace := lax) in
#print V7Degree.shardDegree

/--
info: def Cryptix.CertiAkita.V7Degree.effective : {F E D P R : Type} →
  Cryptix.CertiFRI.Stark.System F D → Cryptix.CertiFRI.Stark.PinnedBatchProof F E D P R → ℕ :=
fun {F E D P R} sys pb => List.foldr max 0 (List.map (V7Degree.shardDegree sys) pb.batch.proofs.toList)
-/
#guard_msgs (whitespace := lax) in
#print V7Degree.effective

/--
info: def Cryptix.CertiAkita.V7Degree.headerDegree : {F D : Type} →
  Cryptix.CertiFRI.Stark.System F D → Cryptix.CertiFRI.Stark.ShardHeader F D → ℕ :=
fun {F D} sys hdr =>
  List.foldr max 0
    (List.map
      (fun x =>
        match x with
        | (ci, pos) => hdr.logDegrees.getD pos 0 + (sys.circuits.getD ci default).quotientDegree.log2)
      (Cryptix.CertiFRI.Stark.activeIndices hdr.active).zipIdx)
-/
#guard_msgs (whitespace := lax) in
#print V7Degree.headerDegree

/--
info: @V7Transport.Map.observeAll : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ (s : S) (xs : List (Cryptix.CertiFRI.Observation F E D)), b.observeAll (f s) xs = f (a.observeAll s xs)
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.observeAll

/--
info: @V7Transport.Map.witness : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ (s : S) (n : ℕ) (w : F), b.checkWitness (f s) n w = ((a.checkWitness s n w).1, f (a.checkWitness s n w).2)
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.witness

/--
info: @V7Transport.Map.indices : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f → ∀ (bits count : ℕ) (s : S), b.sampleIndices bits count (f s) = a.sampleIndices bits count s
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.indices

/--
info: @V7Transport.Map.many : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ (n : ℕ) (s : S),
      Cryptix.CertiFRI.Fri.sampleExtMany b n (f s) =
        ((Cryptix.CertiFRI.Fri.sampleExtMany a n s).1, f (Cryptix.CertiFRI.Fri.sampleExtMany a n s).2)
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.many

/--
info: @V7Transport.Map.schedule : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps E] (s : S) (width groups : ℕ),
      Cryptix.CertiFRI.Fri.TensorSchedule.sample b (f s) width groups =
        ((Cryptix.CertiFRI.Fri.TensorSchedule.sample a s width groups).1,
          f (Cryptix.CertiFRI.Fri.TensorSchedule.sample a s width groups).2)
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.schedule

/--
info: @V7Transport.Map.commits : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] (bits : ℕ) (ds : Array D) (ws : Array F) (n : ℕ)
      (s : S),
      Cryptix.CertiFRI.Fri.commitPhase b bits ds ws n (f s) =
        have v := Cryptix.CertiFRI.Fri.commitPhase a bits ds ws n s;
        (v.1, v.2.1, f v.2.2)
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.commits

/--
info: @V7Transport.Map.tensor : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E] {P R : Type}
      (s : S) (params : Cryptix.CertiFRI.FriParams) (shape : Cryptix.CertiFRI.Fri.ClaimShape) (vs : Array E)
      (proof : Cryptix.CertiFRI.FriProof F E D P R),
      Cryptix.CertiFRI.Fri.transcriptFromTensor b (f s) params shape vs proof =
        Cryptix.CertiFRI.Fri.transcriptFromTensor a s params shape vs proof
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.tensor

/--
info: @V7Transport.Map.multi : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E] {P R : Type}
      (s : S) (params : Cryptix.CertiFRI.FriParams) (shape : Cryptix.CertiFRI.Fri.ClaimShape) (arities : List ℕ)
      (vs : Array E) (proof : Cryptix.CertiFRI.FriProof F E D P R),
      Cryptix.CertiFRI.Fri.transcriptFromTensorMulti b (f s) params shape arities vs proof =
        Cryptix.CertiFRI.Fri.transcriptFromTensorMulti a s params shape arities vs proof
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.multi

/--
info: @V7Transport.Map.lookup : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ (s : S),
      Cryptix.CertiFRI.Stark.lookupChallenges b (f s) =
        have ch := Cryptix.CertiFRI.Stark.lookupChallenges a s;
        (ch.1, ch.2.1, f ch.2.2)
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.lookup

/--
info: @V7Transport.Map.main : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ {P R : Type} (s : S) (proof : Cryptix.CertiFRI.Stark.Proof F E D P R),
      Cryptix.CertiFRI.Stark.mainChallenges b (f s) proof =
        have ch := Cryptix.CertiFRI.Stark.mainChallenges a s proof;
        { alpha := ch.alpha, zeta := ch.zeta, state := f ch.state }
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.main

/--
info: @V7Transport.Map.opening : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E]
      [inst_3 : Cryptix.CertiFRI.TwoAdicOps F] [inst_4 : Cryptix.CertiFRI.ExtensionOps F E]
      (im : Cryptix.CertiFRI.Mmcs F D) (fm : Cryptix.CertiFRI.Mmcs E D) (s : S) (params : Cryptix.CertiFRI.FriParams)
      (claims : Array (Cryptix.CertiFRI.CommitmentOpening E D))
      (π : Cryptix.CertiFRI.FriProof F E D im.MultiProof fm.MultiProof),
      Cryptix.CertiFRI.Fri.verifyClaimsFromTensor im fm b (f s) params claims π =
        Cryptix.CertiFRI.Fri.verifyClaimsFromTensor im fm a s params claims π
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.opening

/--
info: @V7Transport.Map.openingMulti : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E]
      [inst_3 : Cryptix.CertiFRI.TwoAdicOps F] [inst_4 : Cryptix.CertiFRI.ExtensionOps F E]
      (im : Cryptix.CertiFRI.Mmcs F D) (fm : Cryptix.CertiFRI.Mmcs E D) (s : S) (params : Cryptix.CertiFRI.FriParams)
      (claims : Array (Cryptix.CertiFRI.CommitmentOpening E D))
      (π : Cryptix.CertiFRI.FriProof F E D im.MultiProof fm.MultiProof),
      Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity im fm b (f s) params claims π =
        Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity im fm a s params claims π
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.openingMulti

/--
info: @V7Transport.Map.after : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E]
      [inst_3 : Cryptix.CertiFRI.TwoAdicOps F] [inst_4 : Cryptix.CertiFRI.ExtensionOps F E]
      (im : Cryptix.CertiFRI.Mmcs F D) (fm : Cryptix.CertiFRI.Mmcs E D) (multiArity : Bool)
      (sys : Cryptix.CertiFRI.Stark.System F D) (proof : Cryptix.CertiFRI.Stark.Proof F E D im.MultiProof fm.MultiProof)
      (s : S) (beta gamma acc z0 : E) (pins : Array (Array E)),
      Cryptix.CertiFRI.Stark.checkAfterChallengesPinned multiArity im fm b sys proof (f s) beta gamma acc z0 pins =
        Cryptix.CertiFRI.Stark.checkAfterChallengesPinned multiArity im fm a sys proof s beta gamma acc z0 pins
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.after

/--
info: @V7Transport.Map.shard : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E]
      [inst_3 : Cryptix.CertiFRI.TwoAdicOps F] [inst_4 : Cryptix.CertiFRI.ExtensionOps F E]
      (im : Cryptix.CertiFRI.Mmcs F D) (fm : Cryptix.CertiFRI.Mmcs E D) (multiArity : Bool)
      (sys : Cryptix.CertiFRI.Stark.System F D) (proof : Cryptix.CertiFRI.Stark.Proof F E D im.MultiProof fm.MultiProof)
      (s : S) [inst_5 : BEq D] (beta gamma z0 : E) (i : ℕ) (header : Cryptix.CertiFRI.Stark.ShardHeader F D)
      (pins : Array (Array E)),
      Cryptix.CertiFRI.Stark.shardOkPinned multiArity im fm b sys (f s) beta gamma z0 i header pins proof =
        Cryptix.CertiFRI.Stark.shardOkPinned multiArity im fm a sys s beta gamma z0 i header pins proof
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.shard

/--
info: @V7Transport.Map.batch : ∀ {S T F E D : Type} {a : Cryptix.CertiFRI.Challenger S F E D}
  {b : Cryptix.CertiFRI.Challenger T F E D} {f : S → T},
  V7Transport.Map a b f →
    ∀ [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Inhabited D] [inst_2 : Cryptix.CertiFRI.FieldOps E]
      [inst_3 : Cryptix.CertiFRI.TwoAdicOps F] [inst_4 : Cryptix.CertiFRI.ExtensionOps F E]
      (im : Cryptix.CertiFRI.Mmcs F D) (fm : Cryptix.CertiFRI.Mmcs E D) (multiArity : Bool)
      (sys : Cryptix.CertiFRI.Stark.System F D) (s : S) [inst_5 : BEq D]
      (pb : Cryptix.CertiFRI.Stark.PinnedBatchProof F E D im.MultiProof fm.MultiProof),
      Cryptix.CertiFRI.Stark.verifyBatchPinned multiArity im fm b (f s) sys pb =
        Cryptix.CertiFRI.Stark.verifyBatchPinned multiArity im fm a s sys pb
-/
#guard_msgs (whitespace := lax) in
#check @V7Transport.Map.batch

/--
info: @V7Guard.count_iff : ∀ {α : Type} {d : Cryptix.CertiFRI.P3.Wire.Decoder α} {b : ByteArray} {tail : List UInt8}
  {xs : Array α},
  Cryptix.CertiFRI.P3.Wire.vec d b.data.toList = some (xs, tail) → (V7Guard.count b = true ↔ xs.size = 1)
-/
#guard_msgs (whitespace := lax) in
#check @V7Guard.count_iff

/--
info: @V7Guard.first : ∀ {α : Type} {d : Cryptix.CertiFRI.P3.Wire.Decoder α} {b : ByteArray} {tail : List UInt8} {x : α},
  Cryptix.CertiFRI.P3.Wire.vec d b.data.toList = some (#[x], tail) →
    ∃ rest, b.data.toList = Cryptix.CertiFRI.P3.Wire.encU64 1 ++ rest ∧ d rest = some (x, tail)
-/
#guard_msgs (whitespace := lax) in
#check @V7Guard.first

/--
info: @V7Guard.bool_read : Cryptix.CertiFRI.P3.Wire.Reads Cryptix.CertiFRI.P3.Wire.bool fun b => [V7Guard.flag b]
-/
#guard_msgs (whitespace := lax) in
#check @V7Guard.bool_read

/--
info: @V7Guard.Layout.bit : ∀ {body : ByteArray} {v : Array Bool},
  V7Guard.Layout body v → ∀ i < v.size, V7Guard.active body i = v.getD i false
-/
#guard_msgs (whitespace := lax) in
#check @V7Guard.Layout.bit

/--
info: @V7Guard.Layout.fixed : ∀ {F D : Type} {body : ByteArray} {v : Array Bool},
  V7Guard.Layout body v →
    ∀ (sys : Cryptix.CertiFRI.Stark.System F D),
      v.size = sys.circuits.size →
        (V7Guard.mask sys.circuits.size (Cryptix.CertiFRI.Stark.Admissible.hasFixed sys) body = true ↔
          ∀ i < sys.circuits.size, Cryptix.CertiFRI.Stark.Admissible.hasFixed sys i = true → v.getD i false = true)
-/
#guard_msgs (whitespace := lax) in
#check @V7Guard.Layout.fixed

/--
info: @V7Degree.verify_iff : ∀ {σ F E D : Type} [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Cryptix.CertiFRI.FieldOps E]
  [inst_2 : Cryptix.CertiFRI.TwoAdicOps F] [inst_3 : Cryptix.CertiFRI.ExtensionOps F E] [inst_4 : Inhabited D]
  (multi : Bool) (iM : Cryptix.CertiFRI.Mmcs F D) (fM : Cryptix.CertiFRI.Mmcs E D)
  (chal : Cryptix.CertiFRI.Challenger σ F E D) (init : σ) (sys : Cryptix.CertiFRI.Stark.System F D)
  (pb : Cryptix.CertiFRI.Stark.PinnedBatchProof F E D iM.MultiProof fM.MultiProof) (d : ℕ) [inst_5 : BEq D],
  d ≤ sys.maxLogDegree →
    (Cryptix.CertiFRI.Stark.verifyBatchPinned multi iM fM chal init (V7Degree.reduce sys d) pb = true ↔
      Cryptix.CertiFRI.Stark.verifyBatchPinned multi iM fM chal init sys pb = true ∧ V7Degree.effective sys pb ≤ d)
-/
#guard_msgs (whitespace := lax) in
#check @V7Degree.verify_iff

/--
info: @V7Degree.active_verify_iff : ∀ {σ F E D : Type} [inst : Cryptix.CertiFRI.FieldOps F]
  [inst_1 : Cryptix.CertiFRI.FieldOps E] [inst_2 : Cryptix.CertiFRI.ExtensionOps F E]
  [inst_3 : Cryptix.CertiFRI.TwoAdicOps F] [inst_4 : Inhabited D] [inst_5 : BEq D] {multi : Bool}
  {iM : Cryptix.CertiFRI.Mmcs F D} {fM : Cryptix.CertiFRI.Mmcs E D} {chal : Cryptix.CertiFRI.Challenger σ F E D}
  {init : σ} {sys : Cryptix.CertiFRI.Stark.System F D}
  {pb : Cryptix.CertiFRI.Stark.PinnedBatchProof F E D iM.MultiProof fM.MultiProof},
  Cryptix.CertiFRI.Stark.verifyBatchPinned multi iM fM chal init sys pb = true →
    ∀ d ≤ sys.maxLogDegree,
      Cryptix.CertiFRI.Stark.verifyBatchPinned multi iM fM chal init (V7Degree.reduce sys d) pb = true ↔
        ∀ proof ∈ pb.batch.proofs,
          ∀ (ci pos : ℕ),
            (ci, pos) ∈ (Cryptix.CertiFRI.Stark.activeIndices proof.active).zipIdx →
              have k := proof.logDegrees.getD pos 0;
              k ≤ d ∧ k + (sys.circuits.getD ci default).quotientDegree.log2 ≤ d
-/
#guard_msgs (whitespace := lax) in
#check @V7Degree.active_verify_iff

/--
info: V7Degree.core_iff : ∀ (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
  (vk claim : Cryptix.CertiFRI.P3.Digest64)
  (pb :
    Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64 Cryptix.Merkle.Blake2b8Way.v7InputMmcs.MultiProof
      Cryptix.Merkle.Blake2b8Way.v7FriMmcs.MultiProof),
  ∀ d ≤ sys.maxLogDegree,
    Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core (V7Degree.reduce sys d) vk claim pb = true ↔
      Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys vk claim pb = true ∧ V7Degree.effective sys pb ≤ d
-/
#guard_msgs (whitespace := lax) in
#check @V7Degree.core_iff

/--
info: @V7Degree.header_effective : ∀ {σ F E D : Type} [inst : Cryptix.CertiFRI.FieldOps F]
  [inst_1 : Cryptix.CertiFRI.FieldOps E] [inst_2 : Cryptix.CertiFRI.TwoAdicOps F]
  [inst_3 : Cryptix.CertiFRI.ExtensionOps F E] [inst_4 : Inhabited D] [inst_5 : BEq D] {multi : Bool}
  {iM : Cryptix.CertiFRI.Mmcs F D} {fM : Cryptix.CertiFRI.Mmcs E D} {chal : Cryptix.CertiFRI.Challenger σ F E D}
  {init : σ} {sys : Cryptix.CertiFRI.Stark.System F D}
  {pb : Cryptix.CertiFRI.Stark.PinnedBatchProof F E D iM.MultiProof fM.MultiProof}
  {hdr : Cryptix.CertiFRI.Stark.ShardHeader F D},
  Cryptix.CertiFRI.Stark.verifyBatchPinned multi iM fM chal init sys pb = true →
    pb.batch.preamble.headers = #[hdr] → V7Degree.effective sys pb = V7Degree.headerDegree sys hdr
-/
#guard_msgs (whitespace := lax) in
#check @V7Degree.header_effective

/--
info: @V7Degree.transcripts : ∀ {σ F E D P R : Type} (sys : Cryptix.CertiFRI.Stark.System F D) (d : ℕ)
  [inst : Cryptix.CertiFRI.FieldOps F] [inst_1 : Cryptix.CertiFRI.FieldOps E] [inst_2 : Cryptix.CertiFRI.TwoAdicOps F]
  [inst_3 : Cryptix.CertiFRI.ExtensionOps F E] (proof : Cryptix.CertiFRI.Stark.Proof F E D P R) (zeta z0 : E)
  (pins : Array (Array E)) [inst_4 : Inhabited D] (chal : Cryptix.CertiFRI.Challenger σ F E D) (s : σ),
  have old := Cryptix.CertiFRI.Stark.openingClaimsPinned sys proof zeta z0 pins;
  have cur := Cryptix.CertiFRI.Stark.openingClaimsPinned (V7Degree.reduce sys d) proof zeta z0 pins;
  Cryptix.CertiFRI.Fri.transcriptFromTensor chal s (V7Degree.reduce sys d).fri (Cryptix.CertiFRI.Fri.claimShape cur)
        (Cryptix.CertiFRI.Fri.claimValues cur) proof.openingProof =
      Cryptix.CertiFRI.Fri.transcriptFromTensor chal s sys.fri (Cryptix.CertiFRI.Fri.claimShape old)
        (Cryptix.CertiFRI.Fri.claimValues old) proof.openingProof ∧
    Cryptix.CertiFRI.Fri.transcriptFromTensorMulti chal s (V7Degree.reduce sys d).fri
        (Cryptix.CertiFRI.Fri.claimShape cur)
        (Cryptix.CertiFRI.Fri.scheduleOfShape (V7Degree.reduce sys d).fri (Cryptix.CertiFRI.Fri.claimShape cur))
        (Cryptix.CertiFRI.Fri.claimValues cur) proof.openingProof =
      Cryptix.CertiFRI.Fri.transcriptFromTensorMulti chal s sys.fri (Cryptix.CertiFRI.Fri.claimShape old)
        (Cryptix.CertiFRI.Fri.scheduleOfShape sys.fri (Cryptix.CertiFRI.Fri.claimShape old))
        (Cryptix.CertiFRI.Fri.claimValues old) proof.openingProof
-/
#guard_msgs (whitespace := lax) in
#check @V7Degree.transcripts

/--
info: @V7Degree.key_data : ∀ {F D : Type} (sys : Cryptix.CertiFRI.Stark.System F D) (d : ℕ),
  (V7Degree.reduce sys d).circuits = sys.circuits ∧
    (V7Degree.reduce sys d).preprocessedIndices = sys.preprocessedIndices ∧
      (V7Degree.reduce sys d).preprocessedCommit = sys.preprocessedCommit ∧ (V7Degree.reduce sys d).fri = sys.fri
-/
#guard_msgs (whitespace := lax) in
#check @V7Degree.key_data

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.observeAll' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.observeAll

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.witness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.witness

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.indices' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.indices

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.many' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.many

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.schedule' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.schedule

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.commits' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.commits

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.tensor' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.tensor

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.multi' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.multi

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.lookup' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.lookup

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.main' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.main

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.opening' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.opening

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.openingMulti' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.openingMulti

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.after

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.shard

/--
info: 'Cryptix.CertiAkita.V7Transport.Map.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Transport.Map.batch

/--
info: 'Cryptix.CertiAkita.V7Guard.count_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Guard.count_iff

/--
info: 'Cryptix.CertiAkita.V7Guard.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Guard.first

/--
info: 'Cryptix.CertiAkita.V7Guard.bool_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Guard.bool_read

/--
info: 'Cryptix.CertiAkita.V7Guard.Layout.bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Guard.Layout.bit

/--
info: 'Cryptix.CertiAkita.V7Guard.Layout.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Guard.Layout.fixed

/--
info: 'Cryptix.CertiAkita.V7Degree.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Degree.verify_iff

/--
info: 'Cryptix.CertiAkita.V7Degree.active_verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Degree.active_verify_iff

/--
info: 'Cryptix.CertiAkita.V7Degree.core_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Degree.core_iff

/--
info: 'Cryptix.CertiAkita.V7Degree.header_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Degree.header_effective

/--
info: 'Cryptix.CertiAkita.V7Degree.transcripts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Degree.transcripts

/--
info: 'Cryptix.CertiAkita.V7Degree.key_data' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Degree.key_data
