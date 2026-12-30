import Cryptix.CertiWHIR.Params

/-!
# WHIR blinding candidates for the Ix wrapper

Test-only geometry for one blinded proof. Use the matching m = 20 or 22 v7-J slack
numerators and the same per-round checker target at each initial rate.
These certificates concern the WHIR rounds. They do not certify a new
Ix profile, the full joint distribution, or the outer argument.
-/

namespace CryptixTest.CertiAkita.WhirCandidates

open Cryptix.CertiWHIR

def m22b3 : WhirParamCert where
  params := { hop4V7JParams .zk with logBlowup0 := 3, queries := [160, 93, 66, 52, 43] }
  rounds := [
    ⟨23, 3, 82266, 388736040826, 160, 32, 259, 7, 8⟩,
    ⟨20, 5, 26627, 194367939316, 93, 32, 259, 7, 8⟩,
    ⟨17, 7, 14835, 97183645270, 66, 32, 259, 7, 8⟩,
    ⟨14, 9, 13856, 48590525066, 52, 32, 259, 7, 8⟩,
    ⟨11, 11, 9194, 24290071633, 43, 32, 259, 7, 8⟩]

def m22b4 : WhirParamCert where
  params := { hop4V7JParams .zk with logBlowup0 := 4, queries := [121, 78, 58, 47, 40] }
  rounds := [
    ⟨23, 4, 82266, 274877890559, 121, 32, 259, 7, 8⟩,
    ⟨20, 6, 26627, 137438887935, 78, 32, 259, 7, 8⟩,
    ⟨17, 8, 14835, 68719214591, 58, 32, 259, 7, 8⟩,
    ⟨14, 10, 13856, 34358689775, 47, 32, 259, 7, 8⟩,
    ⟨11, 12, 9194, 17175674367, 40, 32, 259, 7, 8⟩]

def m22b5 : WhirParamCert where
  params := { hop4V7JParams .zk with logBlowup0 := 5, queries := [97, 67, 52, 43, 37] }
  rounds := [
    ⟨23, 5, 82266, 194368020413, 97, 32, 259, 7, 8⟩,
    ⟨20, 7, 26627, 97183969658, 67, 32, 259, 7, 8⟩,
    ⟨17, 9, 14835, 48591822635, 52, 32, 259, 7, 8⟩,
    ⟨14, 11, 13856, 24295262533, 43, 32, 259, 7, 8⟩,
    ⟨11, 13, 9194, 12145035816, 37, 32, 259, 7, 8⟩]

/-- The planning grid keeps the round target, prefactor, grinding budget
and base dimensions fixed. All three schedules pass the integer checks. -/
theorem checked :
    [m22b3, m22b4, m22b5].all (fun c =>
      c.checkOK && c.params.logNumRows == 22 && c.params.queryPowBits == 32 &&
      c.rounds.all (fun r =>
        r.targetBits == 259 && r.prefactorNum == 7 && r.prefactorDen == 8)) = true := by
  decide +kernel

/-- Count one authentication path per query before path sharing. This
excludes leaf hashing, transcript draws and the other verifier operations. -/
private def workload (c : WhirParamCert) : Nat × Nat × Nat :=
  let p := c.params.activeParams
  let paths := p.queries.zipIdx.map fun (t, r) => t * p.roundLeaves r
  (p.roundDomain 0, p.queries.sum, paths.sum)

#guard [m22b3, m22b4, m22b5, hop4V7JCert .zk].map workload ==
  [(26, 414, 8969), (27, 344, 7761), (28, 296, 6952), (31, 217, 5719)]

def m20b3 : WhirParamCert where
  params := { v7JParams .zk with logBlowup0 := 3, queries := [165, 96, 69, 54] }
  rounds := [
    ⟨21, 3, 85000, 388735971315, 165, 28, 261, 3, 4⟩,
    ⟨18, 5, 33505, 194367661270, 96, 28, 261, 3, 4⟩,
    ⟨15, 7, 23342, 97182533077, 69, 28, 261, 3, 4⟩,
    ⟨12, 9, 15545, 48586075995, 54, 28, 261, 3, 4⟩]

def m20b4 : WhirParamCert where
  params := { v7JParams .zk with logBlowup0 := 4, queries := [124, 81, 61, 49] }
  rounds := [
    ⟨21, 4, 85000, 274877841407, 124, 28, 261, 3, 4⟩,
    ⟨18, 6, 33505, 137438691327, 81, 28, 261, 3, 4⟩,
    ⟨15, 8, 23342, 68718428151, 61, 28, 261, 3, 4⟩,
    ⟨12, 10, 15545, 34355543807, 49, 28, 261, 3, 4⟩]

def m20b5 : WhirParamCert where
  params := { v7JParams .zk with logBlowup0 := 5, queries := [100, 70, 54, 45] }
  rounds := [
    ⟨21, 5, 85000, 194367985657, 100, 28, 261, 3, 4⟩,
    ⟨18, 7, 33505, 97183830635, 70, 28, 261, 3, 4⟩,
    ⟨15, 9, 23342, 48591266538, 54, 28, 261, 3, 4⟩,
    ⟨12, 11, 15545, 24293037997, 45, 28, 261, 3, 4⟩]

/-- Keep the M22 round targets and recompute the schedule with 28 grinding bits. -/
private def pow28 (c : WhirParamCert) (queries : List Nat) : WhirParamCert where
  params := { c.params with queryPowBits := 28, queries }
  rounds := List.zipWith (fun (r : WhirRoundCert) t => { r with queryPowBits := 28, numQueries := t })
    c.rounds queries

def candidates28 : List WhirParamCert :=
  [m20b3, m20b4, m20b5,
   pow28 m22b3 [163, 95, 68, 53, 44],
   pow28 m22b4 [123, 79, 59, 48, 40],
   pow28 m22b5 [99, 68, 53, 44, 38]]

theorem checked28 : candidates28.all (fun c =>
    c.checkOK && c.params.queryPowBits == 28 &&
    c.rounds.all (fun r => r.targetBits ≥ 259 && r.prefactorNum < r.prefactorDen)) = true := by
  decide +kernel

#guard candidates28.map workload ==
  [(24, 384, 7668), (25, 315, 6580), (26, 269, 5874),
   (26, 423, 9163), (27, 349, 7875), (28, 302, 7092)]

end CryptixTest.CertiAkita.WhirCandidates
