import CryptixProofs.CertiAkita.QuadFoldHonest

/-! Signed carrier challenges and cancellation. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096

/--
info: @[reducible] def Cryptix.CertiAkita.QuadShell.Slot : Type :=
Fin (2 ^ 267)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.Slot

/--
info: @[reducible] def Cryptix.CertiAkita.QuadShell.Challenge : Type :=
Vector Cryptix.CertiAkita.QuadField.F 256
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.Challenge

/--
info: def Cryptix.CertiAkita.QuadShell.slot : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadShell.Slot :=
fun d => Cryptix.CertiAkita.Fp128.UnitShell.slot Cryptix.CertiAkita.Fp128.UnitShell.Profile.d256 d
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.slot

/--
info: def Cryptix.CertiAkita.QuadShell.convert : Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.QuadField.F :=
fun x => if x = 1 then 1 else if x = -1 then -1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.convert

/--
info: def Cryptix.CertiAkita.QuadShell.original : Cryptix.CertiAkita.QuadField.F → Cryptix.CertiAkita.Fp128.F :=
fun x => if x = 1 then 1 else if x = -1 then -1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.original

/--
info: def Cryptix.CertiAkita.QuadShell.decode : Cryptix.CertiAkita.QuadShell.Slot → Cryptix.CertiAkita.QuadShell.Challenge :=
fun x => Vector.map Cryptix.CertiAkita.QuadShell.convert (Cryptix.CertiAkita.Fp128.UnitShell.decode 256 64 267 x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.decode

/--
info: def Cryptix.CertiAkita.QuadShell.draw : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadShell.Challenge :=
fun d => Cryptix.CertiAkita.QuadShell.decode (Cryptix.CertiAkita.QuadShell.slot d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.draw

/--
info: def Cryptix.CertiAkita.QuadShell.encode : Cryptix.CertiAkita.QuadShell.Challenge → ℕ :=
fun v => Cryptix.CertiAkita.Fp128.UnitShell.encode 64 (Vector.map Cryptix.CertiAkita.QuadShell.original v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.encode

/--
info: def Cryptix.CertiAkita.QuadShell.isUnit : Cryptix.CertiAkita.QuadField.F → Bool :=
fun x => x == 1 || x == -1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.isUnit

/--
info: def Cryptix.CertiAkita.QuadShell.allowed : Cryptix.CertiAkita.QuadField.F → Bool :=
fun x => x == 0 || Cryptix.CertiAkita.QuadShell.isUnit x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.allowed

/--
info: def Cryptix.CertiAkita.QuadShell.Valid : Cryptix.CertiAkita.QuadShell.Challenge → Prop :=
fun v =>
  (List.filter Cryptix.CertiAkita.QuadShell.isUnit (Vector.toList v)).length = 64 ∧
    (Vector.toList v).all Cryptix.CertiAkita.QuadShell.allowed = true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.Valid

/--
info: def Cryptix.CertiAkita.QuadShell.signBits : List Cryptix.CertiAkita.QuadField.F → ℕ :=
fun x => List.brecOn x Cryptix.CertiAkita.QuadShell.signBits._f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.signBits

/--
info: def Cryptix.CertiAkita.QuadShell.signWord : Cryptix.CertiAkita.QuadShell.Challenge → Fin (2 ^ 64) :=
fun v => Fin.ofNat (2 ^ 64) (Cryptix.CertiAkita.QuadShell.signBits (Vector.toList v))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.signWord

/--
info: def Cryptix.CertiAkita.QuadShell.supportRank : Cryptix.CertiAkita.QuadShell.Challenge → Fin (2 ^ 203) :=
fun v => Fin.ofNat (2 ^ 203) (Cryptix.CertiAkita.QuadShell.encode v / 2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.supportRank

/--
info: def Cryptix.CertiAkita.QuadShell.Cancel.difference : Cryptix.CertiAkita.QuadShell.Challenge →
  Cryptix.CertiAkita.QuadShell.Challenge → Fin 256 → ℤ :=
fun u v i =>
  ZMod.valMinAbs (Cryptix.CertiAkita.QuadField.scalar (Vector.get u i)) -
    ZMod.valMinAbs (Cryptix.CertiAkita.QuadField.scalar (Vector.get v i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.Cancel.difference

/--
info: def Cryptix.CertiAkita.QuadShell.Cancel.row : {d : ℕ} →
  Polynomial Cryptix.CertiAkita.QuadField.K → Fin d → Fin d → Cryptix.CertiAkita.QuadField.K :=
fun {d} g i j => (Polynomial.X ^ ↑j %ₘ g).coeff ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.Cancel.row

/--
info: def Cryptix.CertiAkita.QuadShell.Cancel.changeRows : {d : ℕ} →
  Polynomial Cryptix.CertiAkita.QuadField.K → Matrix (Fin d) (Fin d) ℤ :=
fun {d} g =>
  Matrix.of fun i j =>
    if ↑i < g.natDegree ∧ g.natDegree ≤ ↑j then ↑(ZMod.val (Cryptix.CertiAkita.QuadShell.Cancel.row g i j))
    else if i = j then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.Cancel.changeRows

/--
info: def Cryptix.CertiAkita.QuadShell.split : Cryptix.CertiAkita.QuadShell.Slot ≃ Fin (2 ^ 203) × Fin (2 ^ 64) :=
(finCongr Cryptix.CertiAkita.QuadShell.split._proof_1).trans finProdFinEquiv.symm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadShell.split

/--
info: Cryptix.CertiAkita.QuadShell.draw_rate : ∀ (v : Cryptix.CertiAkita.QuadShell.Challenge),
  Cryptix.CertiFRI.Oracle.FractionLE (fun d => Cryptix.CertiAkita.QuadShell.draw d = v) (1 / 2 ^ 267)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.draw_rate

/--
info: Cryptix.CertiAkita.QuadShell.sign_rate : ∀ (s : Fin (2 ^ 64)),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun d => Cryptix.CertiAkita.QuadShell.signWord (Cryptix.CertiAkita.QuadShell.draw d) = s) (1 / 2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.sign_rate

/--
info: Cryptix.CertiAkita.QuadShell.rank_rate : ∀ (r : Fin (2 ^ 203)),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun d => Cryptix.CertiAkita.QuadShell.supportRank (Cryptix.CertiAkita.QuadShell.draw d) = r) (1 / 2 ^ 203)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.rank_rate

/--
info: Cryptix.CertiAkita.QuadShell.list_rate : ∀ (targets : List Cryptix.CertiAkita.QuadShell.Challenge),
  Cryptix.CertiFRI.Oracle.FractionLE (fun d => Cryptix.CertiAkita.QuadShell.draw d ∈ targets)
    (↑targets.length / 2 ^ 267)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.list_rate

/--
info: Cryptix.CertiAkita.QuadShell.Cancel.difference_cast : ∀ (u v : Cryptix.CertiAkita.QuadShell.Challenge) (i : Fin 256),
  ↑(Cryptix.CertiAkita.QuadShell.Cancel.difference u v i) =
    Cryptix.CertiAkita.QuadProduct.lift (Vector.get u) i - Cryptix.CertiAkita.QuadProduct.lift (Vector.get v) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.difference_cast

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.difference_ne : ∀ {u v : Cryptix.CertiAkita.QuadShell.Challenge},
  u ≠ v → Cryptix.CertiAkita.QuadShell.Cancel.difference u v ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.difference_ne

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.difference_bound : ∀ {u v : Cryptix.CertiAkita.QuadShell.Challenge},
  Cryptix.CertiAkita.QuadShell.Valid u →
    Cryptix.CertiAkita.QuadShell.Valid v → ∑ i, |Cryptix.CertiAkita.QuadShell.Cancel.difference u v i| ≤ 512
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.difference_bound

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.shift_sub : ∀ {d : ℕ} (a b : Fin d → Cryptix.CertiAkita.QuadField.L),
  Cryptix.CertiAkita.Separation.shift (a - b) =
    Cryptix.CertiAkita.Separation.shift a - Cryptix.CertiAkita.Separation.shift b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.shift_sub

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.shift_convolution : ∀ {d : ℕ} (c x : Fin d → Cryptix.CertiAkita.QuadField.L),
  (Cryptix.CertiAkita.Separation.shift c).mulVec x = Cryptix.CertiAkita.QuadTrace.convolution c x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.shift_convolution

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.injective : ∀ {u v : Cryptix.CertiAkita.QuadShell.Challenge},
  Cryptix.CertiAkita.QuadShell.Valid u →
    Cryptix.CertiAkita.QuadShell.Valid v →
      u ≠ v →
        (Cryptix.CertiAkita.Separation.shift
              (Cryptix.CertiAkita.QuadPartial.liftCarrier (Cryptix.CertiAkita.QuadProduct.lift (Vector.get u)) -
                Cryptix.CertiAkita.QuadPartial.liftCarrier (Cryptix.CertiAkita.QuadProduct.lift (Vector.get v)))).det ≠
          0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.injective

/--
info: @Cryptix.CertiAkita.QuadShell.cancel : ∀ {u v : Cryptix.CertiAkita.QuadShell.Challenge},
  Cryptix.CertiAkita.QuadShell.Valid u →
    Cryptix.CertiAkita.QuadShell.Valid v →
      u ≠ v →
        ∀ {x : Fin 256 → Cryptix.CertiAkita.QuadField.L},
          Cryptix.CertiAkita.QuadTrace.convolution
                (Cryptix.CertiAkita.QuadPartial.liftCarrier (Cryptix.CertiAkita.QuadProduct.lift (Vector.get u))) x =
              Cryptix.CertiAkita.QuadTrace.convolution
                (Cryptix.CertiAkita.QuadPartial.liftCarrier (Cryptix.CertiAkita.QuadProduct.lift (Vector.get v))) x →
            x = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.cancel

/--
info: Cryptix.CertiAkita.QuadShell.Cancel.cap : 512 ^ 256 < ↑Cryptix.CertiAkita.QuadField.p ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.cap

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.divisor : ∀ {a : Fin 256 → ℤ} {v : Fin 256 → Cryptix.CertiAkita.QuadField.K},
  v ≠ 0 →
    (Cryptix.CertiAkita.Separation.shift fun i => ↑(a i)).mulVec v = 0 →
      ↑Cryptix.CertiAkita.QuadField.p ^ 128 ∣ (Cryptix.CertiAkita.Separation.shift a).det
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.divisor

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.base_det : ∀ {a : Fin 256 → ℤ},
  a ≠ 0 → ∑ i, |a i| ≤ 512 → (Cryptix.CertiAkita.Separation.shift fun i => ↑(a i)).det ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.base_det

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.lift_det : ∀ {a : Fin 256 → Cryptix.CertiAkita.QuadField.K},
  (Cryptix.CertiAkita.Separation.shift a).det ≠ 0 →
    (Cryptix.CertiAkita.Separation.shift fun i =>
          (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (a i)).det ≠
      0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.lift_det

/--
info: Cryptix.CertiAkita.QuadShell.Cancel.order_root : orderOf
    (ZMod.unitOfCoprime (Cryptix.CertiAkita.QuadField.p ^ 1) Cryptix.CertiAkita.QuadShell.Cancel.order_root._proof_1) =
  128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.order_root

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.factor_degree : ∀ {g : Polynomial Cryptix.CertiAkita.QuadField.K},
  g ∣ Cryptix.CertiAkita.Separation.modulus 256 Cryptix.CertiAkita.QuadField.K → Irreducible g → g.natDegree = 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.factor_degree

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.factor : ∀ {a v : Fin 256 → Cryptix.CertiAkita.QuadField.K},
  v ≠ 0 →
    (Cryptix.CertiAkita.Separation.shift a).mulVec v = 0 →
      ∃ g,
        g.Monic ∧
          g.natDegree = 128 ∧
            ∀ (j : Fin 256), g ∣ Cryptix.CertiAkita.Separation.encode fun i => Cryptix.CertiAkita.Separation.shift a i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.factor

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.det_change : ∀ {d : ℕ} (g : Polynomial Cryptix.CertiAkita.QuadField.K),
  (Cryptix.CertiAkita.QuadShell.Cancel.changeRows g).det = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.det_change

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.cast_row : ∀ {d : ℕ} {g : Polynomial Cryptix.CertiAkita.QuadField.K},
  g.Monic →
    ∀ {i : Fin d},
      ↑i < g.natDegree →
        ∀ (j : Fin d),
          ↑(Cryptix.CertiAkita.QuadShell.Cancel.changeRows g i j) = Cryptix.CertiAkita.QuadShell.Cancel.row g i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.cast_row

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.remainder : ∀ {d : ℕ} {g : Polynomial Cryptix.CertiAkita.QuadField.K},
  g.Monic →
    ∀ {a : Fin d → Cryptix.CertiAkita.QuadField.K},
      g ∣ Cryptix.CertiAkita.Separation.encode a →
        ∀ (i : Fin d), ∑ j, Cryptix.CertiAkita.QuadShell.Cancel.row g i j * a j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.remainder

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.row_dvd : ∀ {d : ℕ} {g : Polynomial Cryptix.CertiAkita.QuadField.K},
  g.Monic →
    ∀ {B : Matrix (Fin d) (Fin d) ℤ},
      (∀ (j : Fin d), g ∣ Cryptix.CertiAkita.Separation.encode fun i => ↑(B i j)) →
        ∀ (i j : Fin d),
          ↑i < g.natDegree →
            ↑Cryptix.CertiAkita.QuadField.p ∣ (Cryptix.CertiAkita.QuadShell.Cancel.changeRows g * B) i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.row_dvd

/--
info: @Cryptix.CertiAkita.QuadShell.Cancel.divides : ∀ {d : ℕ} {g : Polynomial Cryptix.CertiAkita.QuadField.K},
  g.Monic →
    ∀ {B : Matrix (Fin d) (Fin d) ℤ},
      g.natDegree < d →
        (∀ (j : Fin d), g ∣ Cryptix.CertiAkita.Separation.encode fun i => ↑(B i j)) →
          ↑Cryptix.CertiAkita.QuadField.p ^ g.natDegree ∣ B.det
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Cancel.divides

/--
info: Cryptix.CertiAkita.QuadShell.signs_decode : ∀ (x : Cryptix.CertiAkita.QuadShell.Slot),
  Cryptix.CertiAkita.QuadShell.signBits (Vector.toList (Cryptix.CertiAkita.QuadShell.decode x)) = ↑x % 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.signs_decode

/--
info: Cryptix.CertiAkita.QuadShell.signWord_val : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  ↑(Cryptix.CertiAkita.QuadShell.signWord (Cryptix.CertiAkita.QuadShell.draw d)) =
    ↑(Cryptix.CertiAkita.QuadShell.slot d) % 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.signWord_val

/--
info: Cryptix.CertiAkita.QuadShell.rank_val : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  ↑(Cryptix.CertiAkita.QuadShell.supportRank (Cryptix.CertiAkita.QuadShell.draw d)) =
    ↑(Cryptix.CertiAkita.QuadShell.slot d) / 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.rank_val

/--
info: Cryptix.CertiAkita.QuadShell.split_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadShell.split (Cryptix.CertiAkita.QuadShell.slot d) =
    (Cryptix.CertiAkita.QuadShell.supportRank (Cryptix.CertiAkita.QuadShell.draw d),
      Cryptix.CertiAkita.QuadShell.signWord (Cryptix.CertiAkita.QuadShell.draw d))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.split_draw

/--
info: Cryptix.CertiAkita.QuadShell.slot_balanced : Cryptix.CertiFRI.Oracle.Balanced Cryptix.CertiAkita.QuadShell.slot
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.slot_balanced

/--
info: Cryptix.CertiAkita.QuadShell.joint_balanced : Cryptix.CertiFRI.Oracle.Balanced fun d =>
  (Cryptix.CertiAkita.QuadShell.supportRank (Cryptix.CertiAkita.QuadShell.draw d),
    Cryptix.CertiAkita.QuadShell.signWord (Cryptix.CertiAkita.QuadShell.draw d))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.joint_balanced

/--
info: Cryptix.CertiAkita.QuadShell.sign_balanced : Cryptix.CertiFRI.Oracle.Balanced fun d =>
  Cryptix.CertiAkita.QuadShell.signWord (Cryptix.CertiAkita.QuadShell.draw d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.sign_balanced

/--
info: Cryptix.CertiAkita.QuadShell.rank_balanced : Cryptix.CertiFRI.Oracle.Balanced fun d =>
  Cryptix.CertiAkita.QuadShell.supportRank (Cryptix.CertiAkita.QuadShell.draw d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.rank_balanced

/--
info: @Cryptix.CertiAkita.QuadShell.convert_unit : ∀ {x : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Fp128.UnitShell.allowed x = true →
    Cryptix.CertiAkita.QuadShell.allowed (Cryptix.CertiAkita.QuadShell.convert x) = true ∧
      Cryptix.CertiAkita.QuadShell.isUnit (Cryptix.CertiAkita.QuadShell.convert x) =
          Cryptix.CertiAkita.Fp128.Sparse.isUnit x ∧
        Cryptix.CertiAkita.QuadShell.original (Cryptix.CertiAkita.QuadShell.convert x) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.convert_unit

/--
info: Cryptix.CertiAkita.QuadShell.transfer : ∀ (a : Cryptix.CertiAkita.Fp128.UnitShell.Profile) (x : Fin (2 ^ a.k)),
  have ys := Vector.map Cryptix.CertiAkita.QuadShell.convert (Cryptix.CertiAkita.Fp128.UnitShell.decode a.d a.w a.k x);
  (List.filter Cryptix.CertiAkita.QuadShell.isUnit ys.toList).length = a.w ∧
    ys.toList.all Cryptix.CertiAkita.QuadShell.allowed = true ∧
      Vector.map Cryptix.CertiAkita.QuadShell.original ys = Cryptix.CertiAkita.Fp128.UnitShell.decode a.d a.w a.k x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.transfer

/--
info: Cryptix.CertiAkita.QuadShell.transfer_encode : ∀ (a : Cryptix.CertiAkita.Fp128.UnitShell.Profile) (x : Fin (2 ^ a.k)),
  Cryptix.CertiAkita.Fp128.UnitShell.encode a.w (Cryptix.CertiAkita.Fp128.UnitShell.decode a.d a.w a.k x) = ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.transfer_encode

/--
info: Cryptix.CertiAkita.QuadShell.capacity : ∀ (a : Cryptix.CertiAkita.Fp128.UnitShell.Profile),
  2 ^ a.k ≤ Cryptix.CertiAkita.Fp128.UnitShell.capacity a.d a.w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.capacity

/--
info: Cryptix.CertiAkita.QuadShell.fit : 2 ^ 267 ≤ Cryptix.CertiAkita.Fp128.UnitShell.capacity 256 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.fit

/--
info: Cryptix.CertiAkita.QuadShell.decode_valid : ∀ (x : Cryptix.CertiAkita.QuadShell.Slot),
  Cryptix.CertiAkita.QuadShell.Valid (Cryptix.CertiAkita.QuadShell.decode x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.decode_valid

/--
info: Cryptix.CertiAkita.QuadShell.draw_valid : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadShell.Valid (Cryptix.CertiAkita.QuadShell.draw d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.draw_valid

/--
info: Cryptix.CertiAkita.QuadShell.weight : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  (List.filter Cryptix.CertiAkita.QuadShell.isUnit (Vector.toList (Cryptix.CertiAkita.QuadShell.draw d))).length = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.weight

/--
info: Cryptix.CertiAkita.QuadShell.recover : ∀ (x : Cryptix.CertiAkita.QuadShell.Slot),
  Vector.map Cryptix.CertiAkita.QuadShell.original (Cryptix.CertiAkita.QuadShell.decode x) =
    Cryptix.CertiAkita.Fp128.UnitShell.decode 256 64 267 x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.recover

/--
info: Cryptix.CertiAkita.QuadShell.encode_decode : ∀ (x : Cryptix.CertiAkita.QuadShell.Slot),
  Cryptix.CertiAkita.QuadShell.encode (Cryptix.CertiAkita.QuadShell.decode x) = ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.encode_decode

/--
info: Cryptix.CertiAkita.QuadShell.encode_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadShell.encode (Cryptix.CertiAkita.QuadShell.draw d) = ↑(Cryptix.CertiAkita.QuadShell.slot d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.encode_draw

/--
info: Cryptix.CertiAkita.QuadShell.decode_injective : Function.Injective Cryptix.CertiAkita.QuadShell.decode
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.decode_injective

/--
info: Cryptix.CertiAkita.QuadShell.draw_eq_iff : ∀ (d e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadShell.draw d = Cryptix.CertiAkita.QuadShell.draw e ↔
    Cryptix.CertiAkita.QuadShell.slot d = Cryptix.CertiAkita.QuadShell.slot e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.draw_eq_iff

/--
info: @Cryptix.CertiAkita.QuadShell.Valid.coeff : ∀ {v : Cryptix.CertiAkita.QuadShell.Challenge},
  Cryptix.CertiAkita.QuadShell.Valid v → ∀ (i : Fin 256), Vector.get v i = 0 ∨ Vector.get v i = 1 ∨ Vector.get v i = -1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.Valid.coeff

/--
info: Cryptix.CertiAkita.QuadShell.coeff_bound : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 256),
  (ZMod.valMinAbs (Cryptix.CertiAkita.QuadField.scalar (Vector.get (Cryptix.CertiAkita.QuadShell.draw d) i))).natAbs ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadShell.coeff_bound

/--
info: 'Cryptix.CertiAkita.QuadShell.draw_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.draw_rate

/--
info: 'Cryptix.CertiAkita.QuadShell.sign_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.sign_rate

/--
info: 'Cryptix.CertiAkita.QuadShell.rank_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.rank_rate

/--
info: 'Cryptix.CertiAkita.QuadShell.list_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.list_rate

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.difference_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.difference_cast

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.difference_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.difference_ne

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.difference_bound

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.shift_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.shift_sub

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.shift_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.shift_convolution

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.injective

/--
info: 'Cryptix.CertiAkita.QuadShell.cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.cancel

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.cap

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.divisor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.divisor

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.base_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.base_det

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.lift_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.lift_det

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.order_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.order_root

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.factor_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.factor_degree

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.factor

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.det_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.det_change

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.cast_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.cast_row

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.remainder

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.row_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.row_dvd

/--
info: 'Cryptix.CertiAkita.QuadShell.Cancel.divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Cancel.divides

/--
info: 'Cryptix.CertiAkita.QuadShell.signs_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.signs_decode

/--
info: 'Cryptix.CertiAkita.QuadShell.signWord_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.signWord_val

/--
info: 'Cryptix.CertiAkita.QuadShell.rank_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.rank_val

/--
info: 'Cryptix.CertiAkita.QuadShell.split_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.split_draw

/--
info: 'Cryptix.CertiAkita.QuadShell.slot_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.slot_balanced

/--
info: 'Cryptix.CertiAkita.QuadShell.joint_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.joint_balanced

/--
info: 'Cryptix.CertiAkita.QuadShell.sign_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.sign_balanced

/--
info: 'Cryptix.CertiAkita.QuadShell.rank_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.rank_balanced

/--
info: 'Cryptix.CertiAkita.QuadShell.convert_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.convert_unit

/--
info: 'Cryptix.CertiAkita.QuadShell.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.transfer

/--
info: 'Cryptix.CertiAkita.QuadShell.transfer_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.transfer_encode

/--
info: 'Cryptix.CertiAkita.QuadShell.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.capacity

/--
info: 'Cryptix.CertiAkita.QuadShell.fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.fit

/--
info: 'Cryptix.CertiAkita.QuadShell.decode_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.decode_valid

/--
info: 'Cryptix.CertiAkita.QuadShell.draw_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.draw_valid

/--
info: 'Cryptix.CertiAkita.QuadShell.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.weight

/--
info: 'Cryptix.CertiAkita.QuadShell.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.recover

/--
info: 'Cryptix.CertiAkita.QuadShell.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.encode_decode

/--
info: 'Cryptix.CertiAkita.QuadShell.encode_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.encode_draw

/--
info: 'Cryptix.CertiAkita.QuadShell.decode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.decode_injective

/--
info: 'Cryptix.CertiAkita.QuadShell.draw_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.draw_eq_iff

/--
info: 'Cryptix.CertiAkita.QuadShell.Valid.coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.Valid.coeff

/--
info: 'Cryptix.CertiAkita.QuadShell.coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadShell.coeff_bound
