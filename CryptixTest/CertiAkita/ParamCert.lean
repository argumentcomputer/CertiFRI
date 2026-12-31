import Cryptix.CertiAkita.ParamCert
import Lean

/-! Compact AFQ2 parameter rejection and setup recomputation. -/

namespace CryptixTest.CertiAkita.ParamCert

open Cryptix.CertiAkita Cryptix.CertiAkita.ParamCert
open Cryptix.CertiAkita.OuterAir

private def s := reference.shape
private def t := reference.transcript
private def w := reference.wire
private def p := reference.publicInput
private def f := reference.folding

#guard check reference
#guard metered reference (2^64-101)
#guard !metered reference (2^64-100)
#guard count 1 == 102 && jointCount 1 == 103
#guard (pin? reference (limit+1)).isNone
#guard !check {reference with shape := {s with extension := 1}}
#guard !check {reference with shape := {s with nonresidue := 3}}
#guard !check {reference with shape := {s with airVariables := 10}}
#guard !check {reference with shape := {s with setupScalars := 65535}}
#guard !check {reference with shape := {s with commitment := s.commitment.reverse}}
#guard !check {reference with shape := {s with dLimb := s.commitment}}
#guard !check {reference with folding := {f with nonterminal := [⟨64,31,10,265⟩]}}
#guard !check {reference with folding := {f with responses := 1}}
#guard !check {reference with folding := {f with maxAbs := f.maxAbs + 1}}
#guard !check {reference with transcript := {t with airWork := 11}}
#guard !check {reference with transcript := {t with extraWork := 0}}
#guard !check {reference with transcript := {t with foldWork := 17}}
#guard !check {reference with transcript := {t with workLane := 15}}
#guard !check {reference with transcript := {t with foldQueries := 16}}
#guard !check {reference with transcript := {t with airQueries := 82}}
#guard !check {reference with transcript := {t with ceiling := 2^65}}
#guard !check {reference with transcript := {t with domains := t.domains.reverse}}
#guard !check {reference with wire := {w with magic := "AFQ1".toUTF8}}
#guard !check {reference with wire := {w with compact := false}}
#guard !check {reference with wire := {w with exclusiveCap := 100001}}
#guard !check {reference with publicInput := {p with seed := Fp128.le 32 0}}
#guard !check {reference with publicInput := {p with commitment := Vector.replicate 16 0}}
#guard !check {reference with publicInput := {p with bus := []}}
#guard !check {reference with publicInput := {p with beta := 0}}

private def plan := Shallow.Plan.one .d256 .d512
private def alternative : Certificate :=
  {reference with
    folding := {f with nonterminal := [shell .d256],terminal := some (shell .d512)}
    transcript := {t with domains := Shallow.personal :: t.domains}}

#guard !matchesPlan reference plan
#guard matchesPlan alternative plan
#guard !matchesPlan alternative (.one .d256 .d1024)
#guard !matchesPlan alternative (.two .d256 .d512 .d1024)
#guard !check alternative
#guard (pin? alternative 0).isNone

/- Exercise the full computation of SHAKE pages and the public
commitment independently of the inexpensive static checks above. -/
run_cmd do
  let some _ ← pure (pin? reference limit)
    | throwError "compact AFQ2 pin failed under the default seed"
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  let frame ← IO.FS.readBinFile (dir / "vectors" / "paired_fold.bin")
  unless frame.size == 97215 && frame.size < w.exclusiveCap &&
      Paired.Pinned.compactInput frame do
    throwError "compact AFQ2 fixture rejected by the profile"

end CryptixTest.CertiAkita.ParamCert
