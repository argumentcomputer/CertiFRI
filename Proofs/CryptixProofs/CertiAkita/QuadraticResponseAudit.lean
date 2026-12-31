import CryptixProofs.CertiAkita.FirstFoldBinding
import CryptixProofs.CertiAkita.FoldPairCount
import Cryptix.CertiAkita.QuadraticResponseSmall

/-!
# Statement and axiom locks for bounded responses and conditional counting

The matrix mismatch and uniqueness hypotheses stay explicit. These
lemmas do not assign a security level to either direct opening profile.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.OuterAir

/--
info: @[reducible] def Cryptix.CertiAkita.Fp128.QuadraticResponse.cap : ℕ :=
208896
-/
#guard_msgs (whitespace := lax) in
#print QuadraticResponse.cap

/--
info: def Cryptix.CertiAkita.Fp128.QuadraticResponse.Within : ℕ → F → Prop :=
fun bound x => ↑x ≤ bound ∨ q ≤ ↑x + bound
-/
#guard_msgs (whitespace := lax) in
#print QuadraticResponse.Within

/--
info: def Cryptix.CertiAkita.Fp128.QuadraticResponse.Bounded : QuadraticResponse.Response → Prop :=
fun z => ∀ (j : Fin 52), QuadraticResponse.Small (Vector.get z j)
-/
#guard_msgs (whitespace := lax) in
#print QuadraticResponse.Bounded

/--
info: def Cryptix.CertiAkita.Fp128.QuadraticResponse.response : Grid →
  QuadraticResponse.Challenges → QuadraticResponse.Response :=
fun g c => packedResponse g (QuadraticResponse.polys c)
-/
#guard_msgs (whitespace := lax) in
#print QuadraticResponse.response

/--
info: def Cryptix.CertiAkita.Fp128.QuadraticResponse.sparseEncode : QuadraticResponse.Response → ByteArray :=
fun z => QuadraticResponse.write true (Vector.toList z)
-/
#guard_msgs (whitespace := lax) in
#print QuadraticResponse.sparseEncode

/--
info: def Cryptix.CertiAkita.Fp128.QuadraticResponse.sparseDecode? : ByteArray → Option QuadraticResponse.Response :=
fun b => if 52 ≤ b.size ∧ b.size ≤ QuadraticResponse.sparseMax then QuadraticResponse.parse? true b else none
-/
#guard_msgs (whitespace := lax) in
#print QuadraticResponse.sparseDecode?

/--
info: def Cryptix.CertiAkita.OuterAir.FirstFold.InputMismatch : FirstFold.Setup →
  FirstFold.Blocks → FirstFold.Blocks → Prop :=
fun s x y =>
  have u := CommitBinding.stack s x;
  have v := CommitBinding.stack s y;
  (∃ i, CommitBinding.Mismatch s 4 (outerDigits (Vector.get x i)) (outerDigits (Vector.get y i))) ∨
    CommitBinding.Mismatch s 1 (compressionDigits u FirstFold.InputMismatch._proof_1)
        (compressionDigits v FirstFold.InputMismatch._proof_1) ∨
      CommitBinding.Mismatch s 1 (compressionDigits (CommitBinding.first s u) FirstFold.InputMismatch._proof_2)
        (compressionDigits (CommitBinding.first s v) FirstFold.InputMismatch._proof_2)
-/
#guard_msgs (whitespace := lax) in
#print FirstFold.InputMismatch

/--
info: def Cryptix.CertiAkita.OuterAir.FirstFold.ResponseMismatch : FirstFold.Setup →
  QuadraticResponse.Response → QuadraticResponse.Response → Prop :=
fun s x y =>
  FirstFold.zCols x ≠ FirstFold.zCols y ∧
    QuadraticResponse.Bounded x ∧
      QuadraticResponse.Bounded y ∧
        directImage (Poly.read (Vector.get s)) (FirstFold.zCols x) =
          directImage (Poly.read (Vector.get s)) (FirstFold.zCols y)
-/
#guard_msgs (whitespace := lax) in
#print FirstFold.ResponseMismatch

/--
info: def Cryptix.CertiAkita.OuterAir.FirstFold.BindingResidual : FirstFold.Setup →
  Grid → FirstFold.Opening → QuadraticResponse.Challenges → Prop :=
fun s g o c =>
  have xs := CommitBinding.blocks s g;
  have z := QuadraticResponse.response g c;
  o.inputs ≠ xs ∧ FirstFold.InputMismatch s o.inputs xs ∨ o.inputs = xs ∧ o.z ≠ z ∧ FirstFold.ResponseMismatch s o.z z
-/
#guard_msgs (whitespace := lax) in
#print FirstFold.BindingResidual

/--
info: QuadraticResponse.check_iff : ∀ (z : QuadraticResponse.Response),
  QuadraticResponse.check z = true ↔ QuadraticResponse.Bounded z
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.check_iff

/--
info: QuadraticResponse.digit_bound : ∀ (g : Grid) (i : Fin 8) (j : Fin 52) (k : Fin 512),
  QuadraticResponse.Within 512 (innerDigits g i j k)
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.digit_bound

/--
info: QuadraticResponse.sparse_product : ∀ (v : Vector F 64),
  Sparse.Valid v →
    ∀ (x : Cryptix.CertiAkita.Poly q 64),
      (∀ (k : Fin 64), QuadraticResponse.Within 512 (x k)) →
        ∀ (k : Fin 64), QuadraticResponse.Within (51 * 512) (Poly.mul v.get x k)
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.sparse_product

/--
info: QuadraticResponse.response_bound : ∀ (g : Grid) (c : QuadraticResponse.Challenges),
  (∀ (i : Fin 8), Sparse.Valid (Vector.get c i)) → QuadraticResponse.Bounded (QuadraticResponse.response g c)
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.response_bound

/--
info: @QuadraticResponse.response_checked : ∀ {b : ByteArray} {c : QuadraticResponse.Challenges},
  challenges? b = some c → ∀ (g : Grid), QuadraticResponse.check (QuadraticResponse.response g c) = true
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.response_checked

/--
info: QuadraticResponse.within_code : ∀ (x : F),
  QuadraticResponse.Within QuadraticResponse.cap x ↔ QuadraticResponse.code x ≤ 2 * QuadraticResponse.cap
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.within_code

/--
info: QuadraticResponse.encode_size : ∀ (z : QuadraticResponse.Response),
  (QuadraticResponse.encode z).size = QuadraticResponse.byteSize
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.encode_size

/--
info: QuadraticResponse.encode_iff : ∀ (z : QuadraticResponse.Response) (b : ByteArray),
  QuadraticResponse.encode? z = some b ↔ QuadraticResponse.Bounded z ∧ QuadraticResponse.encode z = b
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.encode_iff

/--
info: QuadraticResponse.sparseEncode_iff : ∀ (z : QuadraticResponse.Response) (b : ByteArray),
  QuadraticResponse.sparseEncode? z = some b ↔ QuadraticResponse.Bounded z ∧ QuadraticResponse.sparseEncode z = b
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.sparseEncode_iff

/--
info: QuadraticResponse.decode_iff : ∀ (b : ByteArray) (z : QuadraticResponse.Response),
  QuadraticResponse.decode? b = some z ↔ QuadraticResponse.Bounded z ∧ QuadraticResponse.encode z = b
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.decode_iff

/--
info: QuadraticResponse.sparse_iff : ∀ (b : ByteArray) (z : QuadraticResponse.Response),
  QuadraticResponse.sparseDecode? b = some z ↔ QuadraticResponse.Bounded z ∧ QuadraticResponse.sparseEncode z = b
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.sparse_iff

/--
info: QuadraticResponse.sparse_size : ∀ (z : QuadraticResponse.Response),
  (QuadraticResponse.sparseEncode z).size = 52 + QuadraticResponse.active z * QuadraticResponse.columnSize
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.sparse_size

/--
info: QuadraticResponse.sparse_bounds : ∀ (z : QuadraticResponse.Response),
  52 ≤ (QuadraticResponse.sparseEncode z).size ∧ (QuadraticResponse.sparseEncode z).size ≤ QuadraticResponse.sparseMax
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.sparse_bounds

/--
info: QuadraticResponse.balanced_high : ∀ (x : F), ↑x < 65536 → ∀ (n : ℕ), 2 ≤ n → Gadget.balanced 512 13 x n = 0
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.balanced_high

/--
info: QuadraticResponse.high_zero : ∀ (g : Grid),
  Disclosure.Small g →
    ∀ (c : QuadraticResponse.Challenges) (j : Fin 52),
      2 ≤ ↑j % 13 → Vector.get (QuadraticResponse.response g c) j = QuadraticResponse.zero
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.high_zero

/--
info: QuadraticResponse.active_small : ∀ (g : Grid),
  Disclosure.Small g →
    ∀ (c : QuadraticResponse.Challenges), QuadraticResponse.active (QuadraticResponse.response g c) ≤ 8
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.active_small

/--
info: QuadraticResponse.sparse_small : ∀ (g : Grid),
  Disclosure.Small g →
    ∀ (c : QuadraticResponse.Challenges), (QuadraticResponse.sparseEncode (QuadraticResponse.response g c)).size ≤ 9780
-/
#guard_msgs (whitespace := lax) in
#check @QuadraticResponse.sparse_small

/--
info: FirstFold.input_mismatch : ∀ (s : FirstFold.Setup) (x y : FirstFold.Blocks),
  x ≠ y → FirstFold.inputPayload s x = FirstFold.inputPayload s y → FirstFold.InputMismatch s x y
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.input_mismatch

/--
info: FirstFold.rows_binding : ∀ (s : FirstFold.Setup) (g : Grid) (r : Request) (p : QuadraticRoot.Point)
  (o : FirstFold.Opening) (c : QuadraticResponse.Challenges),
  (∀ (i : Fin 8), Sparse.Valid (Vector.get c i)) →
    FirstFold.checkRows s (commit s g) r p o c = true →
      FirstFold.BindingResidual s g o c ∨ o.inputs = CommitBinding.blocks s g ∧ o.z = QuadraticResponse.response g c
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.rows_binding

/--
info: FoldPairCount.rate : ∀ (P : (Fin 8 → Cryptix.CertiBlake2b.Digest64) → Prop) (i : Fin 8),
  (∀ (x y : Fin 8 → Cryptix.CertiBlake2b.Digest64),
      P x →
        P y →
          (∀ (j : Fin 8), j ≠ i → (Qrom.unpack (x j)).1 = (Qrom.unpack (y j)).1) →
            (Qrom.unpack (x i)).1 = (Qrom.unpack (y i)).1) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun h => (P fun j => h ⟨↑j, ⋯⟩) ∧ (P fun j => h ⟨8 + ↑j, ⋯⟩) ∧ ↑(Qrom.unpack (h ⟨16, ⋯⟩)).2.2.2 < 2 ^ 110)
      (1 / 2 ^ 274)
-/
#guard_msgs (whitespace := lax) in
#check @FoldPairCount.rate

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.check_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.digit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.digit_bound

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.sparse_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.sparse_product

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.response_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.response_bound

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.response_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.response_checked

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.within_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.within_code

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.encode_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.encode_size

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.encode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.encode_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.sparseEncode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.sparseEncode_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.decode_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.sparse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.sparse_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.sparse_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.sparse_size

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.sparse_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.sparse_bounds

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.balanced_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.balanced_high

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.high_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.high_zero

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.active_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.active_small

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.sparse_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuadraticResponse.sparse_small

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.input_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.input_mismatch

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.rows_binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.rows_binding

/--
info: 'Cryptix.CertiAkita.FoldPairCount.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FoldPairCount.rate
