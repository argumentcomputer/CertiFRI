/-
  Proofs/CryptixProofs/CertiWHIR/Exec/TraceExtract/DagPushCertBase.lean
  ---------------------------------------------------------------------
  Shared production PCC certificate definitions (`certDirectS1`, `certDirectS5`, `certDirectS8`,
  `certBridged`) for all 4 `WhirVerTables` phase tables (covering all 9 `prodWhirVerConfigFor`
  configurations).
-/

import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushSafe

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.WhirVerTables
  Cryptix.CertiWHIR.Hop4Air

/-- Helper to build a 21-bit modification bitmask from a list of RAM addresses using native `Nat` ops. -/
def mkModMask (addrs : List ℕ) : ℕ :=
  addrs.foldl (fun acc a => match slotBitOfNat? a with
    | some b => if hasBit acc b then acc else acc + 2 ^ b
    | none => acc) 0

/-- Shared contiguous subroutine metadata ranges for all 4 production `WhirVerTables`
(`off = 0` for `direct_{s1,s5,s8}`, `off = 6` for `bridged_s1_v7J`). -/
def prodSubRanges (off : ℕ) : List SubRange :=
  [ ⟨973 + off,  1011 + off, 2, .none,      mkModMask [574, 575]⟩,
    ⟨1012 + off, 1036 + off, 2, .none,      mkModMask [374, 574, 575]⟩,
    ⟨1037 + off, 1050 + off, 2, .none,      0⟩,
    ⟨1051 + off, 1071 + off, 2, .none,      mkModMask [574]⟩,
    ⟨1072 + off, 1085 + off, 2, .none,      mkModMask [574]⟩,
    ⟨1086 + off, 1092 + off, 2, .none,      mkModMask [372, 377, 576, 579]⟩,
    ⟨1093 + off, 1116 + off, 5, .none,      mkModMask [377, 576]⟩,
    ⟨1117 + off, 1139 + off, 2, .none,      mkModMask [574]⟩,
    ⟨1140 + off, 1193 + off, 5, .none,      0⟩,
    ⟨1194 + off, 1203 + off, 2, .none,      mkModMask [372]⟩,
    ⟨1204 + off, 1212 + off, 2, .m383Zero,  mkModMask [383]⟩,
    ⟨1213 + off, 1235 + off, 4, .m383Zero,  mkModMask [372, 377, 383]⟩,
    ⟨1236 + off, 1258 + off, 3, .m383Le32,  mkModMask [372, 377, 383]⟩,
    ⟨1259 + off, 1398 + off, 2, .m383Le32,  mkModMask [371, 372, 377, 383, 574, 575, 579]⟩,
    ⟨1399 + off, 1437 + off, 2, .none,      mkModMask [372, 377, 576, 579]⟩,
    ⟨1438 + off, 1446 + off, 2, .none,      mkModMask [374, 574]⟩,
    ⟨1447 + off, 1571 + off, 2, .none,      mkModMask [372, 373, 374, 377, 383, 574, 576, 579]⟩,
    ⟨1572 + off, 1574 + off, 2, .none,      mkModMask [371, 372, 377, 576, 579]⟩,
    ⟨1575 + off, 1660 + off, 3, .none,      mkModMask [372, 377, 576, 579]⟩,
    ⟨1661 + off, 1720 + off, 2, .none,      mkModMask [371, 372, 377, 574, 576, 579]⟩,
    ⟨1721 + off, 1760 + off, 1, .none,      mkModMask [370, 371, 372, 373, 374, 375, 377, 383, 567, 568, 569, 574, 576, 579]⟩,
    ⟨1761 + off, 1791 + off, 2, .none,      mkModMask [574, 579]⟩,
    ⟨1792 + off, 1817 + off, 1, .none,      mkModMask [370, 371, 372, 373, 374, 375, 377, 383, 568, 569, 574, 576, 579]⟩,
    ⟨1818 + off, 1843 + off, 2, .m560Le,    mkModMask [560, 574]⟩,
    ⟨1844 + off, 1921 + off, 1, .none,      mkModMask [372, 377, 567, 569, 574, 576, 579]⟩,
    ⟨1922 + off, 1949 + off, 5, .none,      0⟩,
    ⟨1950 + off, 1977 + off, 5, .m383Zero,  mkModMask [383]⟩,
    ⟨1978 + off, 1999 + off, 2, .m374LtMem, mkModMask [567]⟩ ]

/-- Shared subroutine entry preconditions across all 4 production `WhirVerTables`. -/
def prodSubPres (off memSize : ℕ) : List (ℕ × AbsState) :=
  let t := AbsState.topState
  let ts0 : AbsState := { t with sp := .s0 }
  let t383 : AbsState := { t with m383 := .iv 0 32 }
  [ (973  + off, { t with m373 := .iv 1004 1772 }),
    (1012 + off, { t with m374 := .iv 488 536 }),
    (1037 + off, t),
    (1051 + off, { t with m373 := .iv 432 448 }),
    (1072 + off, { t with m374 := .mh 400 440 601 601 }),
    (1086 + off, { t with m374 := .iv 424 424 }),
    (1093 + off, { t with m579 := .iv 392 424 }),
    (1117 + off, t),
    (1140 + off, t),
    (1155 + off, t),
    (1194 + off, t),
    (1204 + off, t),
    (1213 + off, ts0),
    (1236 + off, t383),
    (1245 + off, t383),
    (1259 + off, t383),
    (1275 + off, t383),
    (1302 + off, t383),
    (1318 + off, t383),
    (1350 + off, t383),
    (1399 + off, t),
    (1438 + off, t),
    (1447 + off, t),
    (1572 + off, t),
    (1575 + off, t),
    (1629 + off, t),
    (1661 + off, t),
    (1681 + off, t),
    (1721 + off, { ts0 with m373 := .iv 2 5 }),
    (1761 + off, t),
    (1792 + off, ts0),
    (1818 + off, { t with m560 := .iv 0 (memSize - 2572) }),
    (1844 + off, { ts0 with m595 := .iv 1 255 }),
    (1922 + off, t),
    (1930 + off, t),
    (1931 + off, t),
    (1939 + off, t),
    (1940 + off, t),
    (1950 + off, t),
    (1978 + off, { t with m374 := .iv 908 memSize }) ]

/-- Shared subroutine loop-header hints across all 4 production `WhirVerTables`. -/
def prodSubHints (off memSize : ℕ) : List (ℕ × AbsState) :=
  let t := AbsState.topState
  let m1 := memSize - 1
  let mQ := memSize - 2572
  let mA := memSize - 1004
  [ (975  + off, { t with m373 := .iv 1004 1772, m575 := .iv 1 (2 * mA) }),
    (986  + off, { t with idx := .iv 0 mA, a0 := .iv 0 mA, m373 := .iv 1004 1772, m575 := .iv 1 (2 * mA) }),
    (994  + off, { t with idx := .iv 0 mA, j := .iv 0 0, a0 := .iv 0 0, m373 := .iv 1004 1772, m575 := .iv 1 (2 * mA) }),
    (1013 + off, { t with m374 := .iv 488 559, m574 := .iv 0 4, rel374 := .s0 }),
    (1022 + off, { t with a1 := .iv 0 3, m374 := .iv 488 559, m574 := .iv 0 3, m575 := .iv 0 4, rel374 := .s_i1 }),
    (1052 + off, { t with m373 := .iv 432 448, m574 := .iv 0 8 }),
    (1072 + off, { t with m374 := .mh 400 440 601 601 }),
    (1073 + off, { t with m374 := .mh 400 440 601 601, m574 := .iv 0 8 }),
    (1094 + off, { t with m576 := .iv 0 4, m579 := .iv 392 424 }),
    (1118 + off, { t with m574 := .iv 0 8 }),
    (1142 + off, { t with idx := .iv 0 m1, a0 := .iv 0 m1 }),
    (1236 + off, { t with m383 := .iv 0 32 }),
    (1260 + off, { t with m383 := .iv 0 32 }),
    (1276 + off, { t with m383 := .iv 0 32 }),
    (1287 + off, { t with m383 := .iv 0 32, m575 := .iv 0 4 }),
    (1303 + off, { t with m383 := .iv 0 32 }),
    (1319 + off, { t with m383 := .iv 0 32 }),
    (1330 + off, { t with m383 := .iv 0 32, m575 := .iv 0 5 }),
    (1367 + off, { t with a0 := .iv 0 32, m383 := .iv 0 32, m574 := .iv 0 32, a0Slot := some .s574 }),
    (1405 + off, { t with a0 := .iv 0 6, m579 := .iv 424 424 }),
    (1438 + off, t),
    (1463 + off, t),
    (1542 + off, t),
    (1582 + off, { t with a0 := .iv 0 7 }),
    (1587 + off, { t with a0 := .iv 0 6 }),
    (1608 + off, { t with a0 := .iv 0 7 }),
    (1632 + off, { t with a0 := .iv 0 7 }),
    (1647 + off, { t with a0 := .iv 0 3, a1 := .iv 80 80 }),
    (1687 + off, { t with m574 := .iv 0 5 }),
    (1689 + off, { t with m574 := .iv 0 4 }),
    (1734 + off, { t with m373 := .iv 2 5, m567 := .iv 1 5, m568 := .iv 2 5, ord567 := .le }),
    (1757 + off, { t with j := .iv 0 5, a0 := .iv 2 5, m375 := .iv 2 5, m567 := .iv 1 5, m568 := .iv 2 5, a0Slot := some .s568, ord567 := .le }),
    (1764 + off, t),
    (1795 + off, { t with m568 := .iv 0 2 }),
    (1803 + off, { t with a0 := .iv 1 2, m568 := .iv 0 2 }),
    (1819 + off, { t with m560 := .iv 0 mQ, m574 := .iv 0 2 }),
    (1850 + off, { t with idx := .iv 1 mQ, a0 := .iv 1 mQ, m595 := .iv 1 255 }),
    (1898 + off, { t with idx := .iv 1 mQ, j := .iv 0 0, a0 := .iv 0 0, m595 := .iv 1 255 }),
    (1914 + off, { t with m574 := .iv 0 8, m579 := .iv 424 424, m595 := .iv 1 255 }) ]

/-- Parameterized main-spine hints covering all 4 production `WhirVerTables`. -/
def prodMainHints (off memSize b16 b254 b296 rCnt fCnt h888 : ℕ) : List (ℕ × AbsState) :=
  let t := AbsState.topState
  let m1 := memSize - 1
  let mQ := memSize - 2572
  let mA := memSize - 1005
  let m373_52 := if off == 0 then 8 else 12
  let m561R := 3 * rCnt + 1
  let m561F := 3 * rCnt + fCnt
  let m561FB := 18 + fCnt
  let m570_464 := if b254 == 24 then mQ else 512
  let m570_568 := memSize - 4237
  let m570_775 := memSize - 5005
  let pSt (u : ℕ) : ℕ := if u < 50 then u else u + off
  [ (pSt 3,   { t with idx := .iv 0 0, j := .iv 0 m1, a0 := .iv 0 m1, a1 := .iv 0 0, a0EqJ := true }),
    (52 + off - (if off == 6 then 3 else 0),
              { t with j := .iv 0 (b16 - 1), a0 := .iv 0 (b16 - 1), m373 := .iv m373_52 m373_52, m375 := .iv 5 5, a0EqJ := true }),
    (113 + off, t),
    (132 + off, { t with m570 := .iv 0 m1, m571 := .iv 3 5 }),
    (144 + off, { t with a0 := .iv 0 m1, m570 := .iv 0 m1, m571 := .iv 3 5 }),
    (230 + off, { t with a0 := .iv 0 0, m373 := .iv 616 616, m374 := .iv 648 648, m570 := .iv 0 m1, m571 := .iv 3 5 }),
    (231 + off, t),
    (278 + off, { t with j := .iv 0 3, a0 := .iv 0 3, a0EqJ := true }),
    (285 + off, { t with j := .iv 0 (b254 - 1), a0 := .iv 0 (b254 - 1), a0EqJ := true }),
    (291 + off, { t with j := .iv 0 b254, a0 := .iv 1 b254, m570 := .iv 0 b254 }),
    (320 + off, { t with j := .iv 0 (b254 - 1), a0 := .iv 0 b254, m570 := .iv 0 b254 }),
    (330 + off, { t with j := .iv 0 119, a0 := .iv 1 120, m570 := .iv 0 120 }),
    (349 + off, { t with j := .iv 0 6, a0 := .iv 0 7, m375 := .iv 120 120, m570 := .iv 0 7 }),
    (362 + off, { t with j := .iv 0 (b296 - 1), a0 := .iv 0 b296, m570 := .iv 0 b296 }),
    (373 + off, { t with j := .iv 0 (b296 - 1), a0 := .iv 1 b296, m570 := .iv 0 20 }),
    (429 + off, { t with m560 := .iv 0 mQ, m561 := .iv 0 m561R, m589 := .iv 0 rCnt, rel561 := .r0 }),
    (442 + off, { t with a0 := .iv 0 (rCnt - 1), m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 3, m589 := .iv 0 (rCnt - 1), rel561 := .r_i0 }),
    (464 + off, { t with a0 := .iv 1 m570_464, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_464, m589 := .iv 0 (rCnt - 1), rel561 := .r_p3 }),
    (501 + off, { t with j := .iv 0 0, m373 := .iv 72 72, m374 := .iv 6 6, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m589 := .iv 0 (rCnt - 1), rel561 := .r_p3 }),
    (518 + off, { t with m373 := .iv 424 424, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 mQ, m589 := .iv 0 (rCnt - 1), rel561 := .r_p3 }),
    (528 + off, { t with m373 := .iv 424 424, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 mQ, m589 := .iv 0 (rCnt - 1), a0Slot := some .s571, rel561 := .r_p3 }),
    (554 + off, { t with a0 := .iv 0 mQ, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 mQ, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (568 + off, { t with a0 := .iv 0 7, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_568, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (577 + off, { t with a0 := .iv 0 10, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_568, m571 := .iv 0 10, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (588 + off, { t with m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_568, m571 := .iv 0 9, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (604 + off, { t with j := .iv 0 0, a0 := .iv 0 0, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_568, m571 := .iv 0 9, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (633 + off, { t with a0 := .iv 0 39, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_568, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (640 + off, { t with a0 := .iv 1 40, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m569 := .iv 0 32, m570 := .iv 0 m570_568, m571 := .iv 0 3, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3, rel569 := .l0 }),
    (715 + off, { t with m560 := .iv 0 mQ, m561 := .iv 0 m561R, m569 := .iv 0 32, m570 := .iv 0 m570_568, m571 := .iv 0 8, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (775 + off, { t with m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_775, m571 := .iv 0 3, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (782 + off, { t with m374 := .iv 908 memSize, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 m570_775, m571 := .iv 0 2, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (811 + off, { t with m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 mQ, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (849 + off, { t with m560 := .iv 0 mQ, m561 := .iv 0 m561R, m589 := .iv 0 (rCnt - 2), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (879 + off, { t with a0 := .iv 1 mQ, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 mQ, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (888 + off, { t with j := .iv 0 h888, a0 := .iv h888 h888, m560 := .iv 0 mQ, m561 := .iv 0 m561R, m570 := .iv 0 mQ, m589 := .iv 0 (rCnt - 1), m595 := .iv 1 255, nz595 := true, rel561 := .r_p3 }),
    (898 + off, { t with a0 := .iv 1 fCnt, m560 := .iv 0 mQ, m561 := .iv 0 m561FB, m570 := .iv 0 fCnt, m589 := .iv 0 rCnt, rel561 := .f_i0 }),
    (915 + off, { t with m373 := .iv 808 808, m374 := .iv 860 860, m375 := .iv m561F m561F, m560 := .iv 0 mQ, m561 := .iv 0 m561FB, m570 := .iv 0 mA, m589 := .iv 0 rCnt }),
    (925 + off, { t with m373 := .iv 808 808, m374 := .iv 860 860, m375 := .iv m561F m561F, m560 := .iv 0 mQ, m561 := .iv 0 m561FB, m570 := .iv 0 mA, m589 := .iv 0 rCnt }),
    (939 + off, { t with a0 := .iv 0 fCnt, m373 := .iv 808 808, m374 := .iv 860 860, m375 := .iv m561F m561F, m560 := .iv 0 mQ, m561 := .iv 0 m561FB, m570 := .iv 0 mA, m571 := .iv 0 fCnt, m589 := .iv 0 rCnt }),
    (944 + off, { t with idx := .iv 0 mQ, a0 := .iv 0 mQ, m373 := .iv 808 808, m374 := .iv 860 860, m375 := .iv m561F m561F, m560 := .iv 0 mQ, m561 := .iv 0 m561FB, m570 := .iv 0 mA, m571 := .iv 0 (fCnt - 1), m589 := .iv 0 rCnt }) ]

def prodPushes (off b16 b254 b296 : ℕ) : List PushSpec :=
  let o1 := if off == 6 then 3 else 0
  [ ⟨53 + o1,   .jLoop,    16,  b16,  52 + o1,  56 + o1⟩,
    ⟨93 + off,  .single,   64,  1,    93 + off, 93 + off⟩,
    ⟨98 + off,  .single,   65,  1,    98 + off, 98 + off⟩,
    ⟨279 + off, .jLoop,    218, 4,    278 + off, 282 + off⟩,
    ⟨286 + off, .jLoop,    254, b254, 285 + off, 289 + off⟩,
    ⟨297 + off, .m570Loop, 222, b254, 291 + off, 298 + off⟩,
    ⟨303 + off, .single,   286, 1,    303 + off, 303 + off⟩,
    ⟨308 + off, .single,   287, 1,    308 + off, 308 + off⟩,
    ⟨315 + off, .single,   288, 1,    315 + off, 315 + off⟩,
    ⟨327 + off, .m570Loop, 186, b254, 320 + off, 328 + off⟩,
    ⟨336 + off, .m570Loop, 66,  120,  330 + off, 338 + off⟩,
    ⟨355 + off, .m570Loop, 289, 7,    349 + off, 356 + off⟩,
    ⟨369 + off, .m570Loop, 296, b296, 362 + off, 371 + off⟩,
    ⟨379 + off, .m570Loop, 328, 20,   373 + off, 381 + off⟩,
    ⟨416 + off, .single,   348, 1,    416 + off, 416 + off⟩ ]

def mkProdCert (off memSize b16 b254 b296 rCnt fCnt h888 : ℕ) : DagPushCert where
  subStart := 973 + off
  rejectSt := 971 + off
  pushes := prodPushes off b16 b254 b296
  subRanges := prodSubRanges off
  subPres := prodSubPres off memSize
  hints := prodMainHints off memSize b16 b254 b296 rCnt fCnt h888 ++ prodSubHints off memSize

def certDirectS1 : DagPushCert := mkProdCert 0 7564 32 22 24 5 9 511
def certDirectS5 : DagPushCert := mkProdCert 0 9100 32 24 26 6 8 255
def certDirectS8 : DagPushCert := mkProdCert 0 9100 32 25 27 6 9 511
def certBridged  : DagPushCert := mkProdCert 6 7564 48 22 24 5 9 511

end Cryptix.CertiWHIR.Exec.TraceExtract
