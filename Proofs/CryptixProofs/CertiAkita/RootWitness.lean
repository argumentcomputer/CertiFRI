import Cryptix.CertiAkita.RootSound
import CryptixProofs.CertiAkita.SolverExample

/-!
# An accepted public root certificate with checked extraction

The cap-one terminal fixture solves to an all-zero table. Its root
response is zero for any sign vector. Three concrete slots suffice to
witness coverage of both coordinates in the 273-slot packet.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

section Zeros

variable {q : ℕ} [NeZero q]

private theorem dot_null (n : ℕ) (a : ℕ → R q) : R.dot n a (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [R.dot, ih]
    apply R.ext <;> simp

private theorem decode_null (b : Fin q) (n : ℕ) : R.decode b n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [R.decode_succ, ih]
    apply R.ext <;> simp [R.scale]

private theorem extend_null (n : ℕ) :
    FoldExtract.extend (fun _ : Fin n => (0 : R q)) = fun _ => 0 := by
  funext i
  simp [FoldExtract.extend]

private theorem table_congr {t : TerminalExtract.Statement q}
    {u v : TerminalExtract.Opening t} (eq : u.source = v.source) : u.table = v.table := by
  obtain ⟨a, _⟩ := u
  obtain ⟨b, _⟩ := v
  change a = b at eq
  subst b
  rfl

end Zeros

private abbrev zeroTable : FoldRows.Table params := fun _ => 0

private theorem get_null (i : ℕ) :
    params.layout.get (FoldRows.read params zeroTable) i = fun _ => 0 := by
  funext j
  apply R.ext <;> simp [Layout.get, FoldRows.read, zeroTable]

private theorem readFour_null (i : ℕ) :
    params.readFour (FoldRows.read params zeroTable) i = 0 := by
  rw [Params.readFour, get_null, decode_null]

private theorem paths_null : FoldRows.paths params zeroTable =
    ⟨fun _ => 0, fun _ => 0⟩ := by
  simp only [FoldRows.paths, readFour_null]

private theorem response_null : FoldRows.response params zeroTable = fun _ => 0 := by
  funext i
  exact readFour_null _

/-- Only the nine radix-four and seventeen binary digit positions
require a concrete calculation in this fixture. -/
private theorem planes_null :
    params.planes (fun _ => 0) = fun _ => 0 := by
  have digits : ∀ j : Fin params.n, R.four params.n (0 : R modulus) j.val = 0 := by
    decide +kernel
  funext i
  exact digits ⟨i % params.n, Nat.mod_lt _ (by decide)⟩

private theorem bits_null : R.bits params.m (0 : R modulus) = fun _ => 0 := by
  have digits : ∀ j : Fin params.m, R.bits params.m (0 : R modulus) j.val = 0 := by
    decide +kernel
  funext i
  by_cases h : i < params.m
  · exact digits ⟨i,h⟩
  · apply R.ext <;> simp [R.bits, Gadget.binary_past _ _ _ (Nat.le_of_not_lt h)]

private theorem canonical_null : FoldRows.Canonical params zeroTable := by
  simp only [FoldRows.Canonical, get_null, paths_null, extend_null, planes_null,
    Params.readBits, decode_null, bits_null, implies_true, and_true]

private theorem payload_null : params.payload (fun _ => 0) = 0 := by
  simp only [Params.payload, Params.raw, Params.compress, planes_null, bits_null, dot_null]

private theorem path_valid : FoldExtract.PathOK params (RootBatch.statement 0 point 0 4 opening)
    (FoldRows.paths params zeroTable) := by
  rw [paths_null]
  refine ⟨by decide, by decide +kernel, rfl, ?_, ?_, ?_⟩
  · rw [extend_null, payload_null]
    rfl
  · rw [extend_null, payload_null]
    rfl
  · rw [extend_null]
    rfl

private theorem relation_null (c : ℕ → R modulus) :
    RootBatch.relation params (RootBatch.statement 0 point 0 4 opening)
      (FoldRows.paths params zeroTable) c (fun _ => 0) := by
  rw [paths_null]
  simp only [RootBatch.relation, extend_null, dot_null, Source.project, decode_null]
  refine ⟨trivial, ?_, ?_⟩
  · apply R.ext <;> simp [R.scale]
  · intro _
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem admissible : RootBatch.admissible params 0 point 0 4 oracle opening zeroTable := by
  refine ⟨by decide, by decide +kernel, canonical_null, path_valid, ?_⟩
  rw [response_null]
  exact relation_null _

private def base : RootBatch.Base params := ⟨opening, terminal.r, zeroTable⟩

private theorem prepared_base :
    RootBatch.prepare? params 0 point 0 4 oracle opening = some base := by
  have checked : TerminalBatch.checkedPoint? params oracle 0 point 0 opening = some terminal.r :=
    (TerminalBatch.checkedPoint_iff ..).mpr ⟨typed, rfl⟩
  obtain ⟨out, solved, _, source⟩ := solve_example
  have table : out.table = fun _ => 0 := (table_congr source).trans witness_table
  unfold RootBatch.prepare?
  refine Option.bind_eq_some_iff.mpr ⟨terminal.r, checked, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨out, solved, ?_⟩
  let t : FoldRows.Table params := fun i => out.table i.val
  have ht : t = zeroTable := by unfold t; rw [table]
  change (if RootBatch.admissible params 0 point 0 4 oracle opening t then
      some (RootBatch.Base.mk opening terminal.r t) else none) = some base
  rw [ht, ite_eq_left admissible]
  rfl

/-- The executable terminal solver supplies the root check's zero table. -/
theorem root_prepared :
    ∃ b, RootBatch.prepare? params 0 point 0 4 oracle opening = some b ∧
      b.table = fun _ => 0 :=
  ⟨base, prepared_base, rfl⟩

private abbrev zeroResponses : Fin 273 → FoldExtract.Response params := fun _ _ => 0

/-- The original opening follows the four-byte header. The additional
slots contain zero ring responses, in the verifier's canonical codec. -/
def rootPacket : ByteArray :=
  RootPacket.header ++ (bytes ++ RootPacket.extraBytes params 273 zeroResponses)

theorem root_encoded :
    RootPacket.encode? params oracle.tries 273 (opening, zeroResponses) = some rootPacket :=
  RootPacket.encode_append params oracle 273 opening zeroResponses bytes
    (Wire.encode_decode_opening params oracle bytes opening decoded)

theorem root_decoded :
    RootPacket.decode? params oracle.tries 273 rootPacket = some (opening, zeroResponses) :=
  RootPacket.decode_encode params oracle.tries 273 _ _ root_encoded

theorem root_byte_count : rootPacket.size = 32735 :=
  (RootPacket.encode_size params oracle.tries 273 _ _ root_encoded).trans (by decide +kernel)

theorem root_prefix : RootPacket.prefix params 1 rootPacket = bytes := by
  have dec := RootPacket.decode_prefix params oracle 273 _ _ root_decoded
  have enc := Wire.encode_decode_opening params oracle _ _ dec
  exact Option.some.inj (enc.symm.trans encoded)

private theorem root_read :
    RootBatch.read? params oracle 0 point 0 4 273 rootPacket = some (base, zeroResponses) :=
  (RootBatch.read_iff ..).mpr ⟨by decide, root_decoded, prepared_base⟩

/-- Acceptance of the same bytes for every choice of the extra draw. -/
theorem root_accepted (G : RootBatch.Draw params 1 273) :
    RootBatch.verifyPacket params oracle 0 point 0 4 273 G rootPacket = true := by
  apply (RootBatch.accepted_iff ..).mpr
  exact ⟨_, root_read, fun i => ⟨path_valid, relation_null _⟩⟩

/-- Slots 0, 1 and 4 yield (+1,+1), (−1,+1) and (+1,−1). -/
def rootDraw : RootBatch.Draw params 1 273 := fun item =>
  (0, Fin.ofNat _ item.2.val)

private theorem coordinates (i : Fin params.count) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  revert i
  decide +kernel

private theorem root_pairs :
    RootBatch.Covered params (RootBatch.coins params oracle 0 point 0 273 rootDraw base) := by
  intro i
  rcases coordinates i with rfl | rfl
  · refine ⟨0, 1, ?_⟩
    funext j
    rcases coordinates j with rfl | rfl <;> rfl
  · refine ⟨0, 4, ?_⟩
    funext j
    rcases coordinates j with rfl | rfl <;> rfl

theorem root_covered :
    RootBatch.verifyCovered params oracle 0 point 0 4 273 rootDraw rootPacket = true :=
  (RootBatch.covered_at params oracle 0 point 0 4 273 rootDraw rootPacket
    root_read (root_accepted rootDraw)).mpr root_pairs

/-- The checked extractor returns a weak opening for the original
commitment and value on this concrete covered transcript. -/
theorem root_nonvacuous :
    rootPacket.size = 32735 ∧ RootPacket.prefix params 1 rootPacket = bytes ∧
    (∀ G, RootBatch.verifyPacket params oracle 0 point 0 4 273 G rootPacket = true) ∧
    RootBatch.verifyCovered params oracle 0 point 0 4 273 rootDraw rootPacket = true ∧
    ∃ out, RootBatch.extract? params oracle 0 point 0 4 273 rootDraw rootPacket = some out ∧
      RootBatch.Valid params oracle 0 point 0 4 273 rootDraw rootPacket out := by
  have h : (RootBatch.extract? params oracle 0 point 0 4 273 rootDraw rootPacket).isSome =
      true := root_covered
  obtain ⟨out, success⟩ := Option.isSome_iff_exists.mp h
  exact ⟨root_byte_count, root_prefix, root_accepted, root_covered, out, success,
    RootBatch.extract_sound params oracle 0 point 0 4 273 rootDraw rootPacket success⟩

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
