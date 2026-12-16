import Mathlib
import U09T2_Interval
import U09T2_Regime
/-! # Table rows: configurations and certified checks -/
namespace U09T2
open TupC2

/-- Configuration of the table row with memory `0.1625` (`k = 6`): chain cosines and bucket cosines. -/
def row01L : List (ℚ × ℚ) := [((680107 / 2000000 : ℚ), (743419 / 10000000 : ℚ)), ((2073457 / 5000000 : ℚ), (1413321 / 5000000 : ℚ)), ((2073457 / 5000000 : ℚ), (1413321 / 5000000 : ℚ)), ((2073457 / 5000000 : ℚ), (1413321 / 5000000 : ℚ)), ((5951813 / 10000000 : ℚ), (1413321 / 5000000 : ℚ))]
def row01H : List (ℚ × ℚ × ℚ) := [((680107 / 2000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((2073457 / 5000000 : ℚ), (114886596259 / 100000000000 : ℚ), (1148865962591 / 1000000000000 : ℚ)), ((2073457 / 5000000 : ℚ), (233841256507 / 200000000000 : ℚ), (1169206282537 / 1000000000000 : ℚ)), ((2073457 / 5000000 : ℚ), (236416898781 / 200000000000 : ℚ), (295521123477 / 250000000000 : ℚ)), ((5951813 / 10000000 : ℚ), (1190345833503 / 1000000000000 : ℚ), (595172916753 / 500000000000 : ℚ))]
theorem row01_chk : rowChk row01L row01H (13 / 80 : ℚ) (149131 / 500000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.165` (`k = 6`): chain cosines and bucket cosines. -/
def row02L : List (ℚ × ℚ) := [((1825489 / 5000000 : ℚ), (1474497 / 10000000 : ℚ)), ((4166191 / 10000000 : ℚ), (2885433 / 10000000 : ℚ)), ((4166191 / 10000000 : ℚ), (360679 / 1250000 : ℚ)), ((4166191 / 10000000 : ℚ), (2885433 / 10000000 : ℚ)), ((738059 / 1250000 : ℚ), (360679 / 1250000 : ℚ))]
def row02H : List (ℚ × ℚ × ℚ) := [((1825489 / 5000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((4166191 / 10000000 : ℚ), (1126855980149 / 1000000000000 : ℚ), (1126855980151 / 1000000000000 : ℚ)), ((4166191 / 10000000 : ℚ), (288407800631 / 250000000000 : ℚ), (576815601263 / 500000000000 : ℚ)), ((4166191 / 10000000 : ℚ), (234061134303 / 200000000000 : ℚ), (585152835759 / 500000000000 : ℚ)), ((738059 / 1250000 : ℚ), (9225606473 / 7812500000 : ℚ), (295219407137 / 250000000000 : ℚ))]
theorem row02_chk : rowChk row02L row02H (33 / 200 : ℚ) (296819 / 1000000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.1675` (`k = 6`): chain cosines and bucket cosines. -/
def row03L : List (ℚ × ℚ) := [((1938361 / 5000000 : ℚ), (2227181 / 10000000 : ℚ)), ((2090981 / 5000000 : ℚ), (1476643 / 5000000 : ℚ)), ((2090981 / 5000000 : ℚ), (1476643 / 5000000 : ℚ)), ((2090981 / 5000000 : ℚ), (590657 / 2000000 : ℚ)), ((2932083 / 5000000 : ℚ), (1476643 / 5000000 : ℚ))]
def row03H : List (ℚ × ℚ × ℚ) := [((1938361 / 5000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((2090981 / 5000000 : ℚ), (55332079303 / 50000000000 : ℚ), (553320793031 / 500000000000 : ℚ)), ((2090981 / 5000000 : ℚ), (1139767076157 / 1000000000000 : ℚ), (1139767076159 / 1000000000000 : ℚ)), ((2090981 / 5000000 : ℚ), (1160076061137 / 1000000000000 : ℚ), (1160076061139 / 1000000000000 : ℚ)), ((2932083 / 5000000 : ℚ), (146602015817 / 125000000000 : ℚ), (58640806327 / 50000000000 : ℚ))]
theorem row03_chk : rowChk row03L row03H (67 / 400 : ℚ) (36963 / 125000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.17` (`k = 5`): chain cosines and bucket cosines. -/
def row04L : List (ℚ × ℚ) := [((3731799 / 10000000 : ℚ), (2476749 / 10000000 : ℚ)), ((814007 / 2000000 : ℚ), (334569 / 1000000 : ℚ)), ((814007 / 2000000 : ℚ), (334569 / 1000000 : ℚ)), ((2957199 / 5000000 : ℚ), (3345691 / 10000000 : ℚ))]
def row04H : List (ℚ × ℚ × ℚ) := [((3731799 / 10000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((814007 / 2000000 : ℚ), (17494699253 / 15625000000 : ℚ), (1119660752193 / 1000000000000 : ℚ)), ((814007 / 2000000 : ℚ), (1158545860157 / 1000000000000 : ℚ), (1158545860159 / 1000000000000 : ℚ)), ((2957199 / 5000000 : ℚ), (1182862659017 / 1000000000000 : ℚ), (59143132951 / 50000000000 : ℚ))]
theorem row04_chk : rowChk row04L row04H (17 / 100 : ℚ) (11773 / 40000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.1725` (`k = 5`): chain cosines and bucket cosines. -/
def row05L : List (ℚ × ℚ) := [((3899493 / 10000000 : ℚ), (1319193 / 5000000 : ℚ)), ((4143713 / 10000000 : ℚ), (3267919 / 10000000 : ℚ)), ((4143713 / 10000000 : ℚ), (3267919 / 10000000 : ℚ)), ((2913453 / 5000000 : ℚ), (1633961 / 5000000 : ℚ))]
def row05H : List (ℚ × ℚ × ℚ) := [((3899493 / 10000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((4143713 / 10000000 : ℚ), (1104582002387 / 1000000000000 : ℚ), (1104582002389 / 1000000000000 : ℚ)), ((4143713 / 10000000 : ℚ), (285557266523 / 250000000000 : ℚ), (571114533047 / 500000000000 : ℚ)), ((2913453 / 5000000 : ℚ), (1165364043291 / 1000000000000 : ℚ), (1165364043293 / 1000000000000 : ℚ))]
theorem row05_chk : rowChk row05L row05H (69 / 400 : ℚ) (292943 / 1000000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.175` (`k = 5`): chain cosines and bucket cosines. -/
def row06L : List (ℚ × ℚ) := [((809301 / 2000000 : ℚ), (34717 / 125000 : ℚ)), ((2105143 / 5000000 : ℚ), (1598609 / 5000000 : ℚ)), ((2105143 / 5000000 : ℚ), (1598609 / 5000000 : ℚ)), ((5749459 / 10000000 : ℚ), (1598609 / 5000000 : ℚ))]
def row06H : List (ℚ × ℚ × ℚ) := [((809301 / 2000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((2105143 / 5000000 : ℚ), (1091191550553 / 1000000000000 : ℚ), (545595775277 / 500000000000 : ℚ)), ((2105143 / 5000000 : ℚ), (1127764735339 / 1000000000000 : ℚ), (1127764735341 / 1000000000000 : ℚ)), ((5749459 / 10000000 : ℚ), (45994971603 / 40000000000 : ℚ), (1149874290077 / 1000000000000 : ℚ))]
theorem row06_chk : rowChk row06L row06H (7 / 40 : ℚ) (2337 / 8000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.1775` (`k = 4`): chain cosines and bucket cosines. -/
def row07L : List (ℚ × ℚ) := [((3699073 / 10000000 : ℚ), (736093 / 2500000 : ℚ)), ((4032281 / 10000000 : ℚ), (146937 / 400000 : ℚ)), ((5820039 / 10000000 : ℚ), (3673429 / 10000000 : ℚ))]
def row07H : List (ℚ × ℚ × ℚ) := [((3699073 / 10000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((4032281 / 10000000 : ℚ), (1122579796717 / 1000000000000 : ℚ), (1122579796719 / 1000000000000 : ℚ)), ((5820039 / 10000000 : ℚ), (116399053387 / 100000000000 : ℚ), (72749408367 / 62500000000 : ℚ))]
theorem row07_chk : rowChk row07L row07H (71 / 400 : ℚ) (11583 / 40000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.18` (`k = 4`): chain cosines and bucket cosines. -/
def row08L : List (ℚ × ℚ) := [((782833 / 2000000 : ℚ), (307989 / 1000000 : ℚ)), ((2065743 / 5000000 : ℚ), (1782767 / 5000000 : ℚ)), ((2856563 / 5000000 : ℚ), (1782849 / 5000000 : ℚ))]
def row08H : List (ℚ × ℚ × ℚ) := [((782833 / 2000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((2065743 / 5000000 : ℚ), (137906614689 / 125000000000 : ℚ), (1103252917513 / 1000000000000 : ℚ)), ((2856563 / 5000000 : ℚ), (285651908291 / 250000000000 : ℚ), (571303816583 / 500000000000 : ℚ))]
theorem row08_chk : rowChk row08L row08H (9 / 50 : ℚ) (288099 / 1000000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.1825` (`k = 4`): chain cosines and bucket cosines. -/
def row09L : List (ℚ × ℚ) := [((4089559 / 10000000 : ℚ), (398931 / 1250000 : ℚ)), ((4214061 / 10000000 : ℚ), (868637 / 2500000 : ℚ)), ((5625367 / 10000000 : ℚ), (3474549 / 10000000 : ℚ))]
def row09H : List (ℚ × ℚ × ℚ) := [((4089559 / 10000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((4214061 / 10000000 : ℚ), (135904849527 / 125000000000 : ℚ), (543619398109 / 500000000000 : ℚ)), ((5625367 / 10000000 : ℚ), (140631948619 / 125000000000 : ℚ), (562527794477 / 500000000000 : ℚ))]
theorem row09_chk : rowChk row09L row09H (73 / 400 : ℚ) (287459 / 1000000 : ℚ) = true := by decide +kernel

/-- Configuration of the table row with memory `0.1846` (`k = 4`): chain cosines and bucket cosines. -/
def row10L : List (ℚ × ℚ) := [((2108973 / 5000000 : ℚ), (3275659 / 10000000 : ℚ)), ((4275103 / 10000000 : ℚ), (851751 / 2500000 : ℚ)), ((1112201 / 2000000 : ℚ), (851751 / 2500000 : ℚ))]
def row10H : List (ℚ × ℚ × ℚ) := [((2108973 / 5000000 : ℚ), (1 / 1 : ℚ), (1000000000001 / 1000000000000 : ℚ)), ((4275103 / 10000000 : ℚ), (1075365426261 / 1000000000000 : ℚ), (1075365426263 / 1000000000000 : ℚ)), ((1112201 / 2000000 : ℚ), (556091541029 / 500000000000 : ℚ), (55609154103 / 50000000000 : ℚ))]
theorem row10_chk : rowChk row10L row10H (923 / 5000 : ℚ) (143657 / 500000 : ℚ) = true := by decide +kernel

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row01L`. -/
theorem row01_regime : Regime (memOf (castL row01L)) (castL row01L) :=
  regimeChk_sound (L := row01L) (sq := row01H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row02L`. -/
theorem row02_regime : Regime (memOf (castL row02L)) (castL row02L) :=
  regimeChk_sound (L := row02L) (sq := row02H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row03L`. -/
theorem row03_regime : Regime (memOf (castL row03L)) (castL row03L) :=
  regimeChk_sound (L := row03L) (sq := row03H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row04L`. -/
theorem row04_regime : Regime (memOf (castL row04L)) (castL row04L) :=
  regimeChk_sound (L := row04L) (sq := row04H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row05L`. -/
theorem row05_regime : Regime (memOf (castL row05L)) (castL row05L) :=
  regimeChk_sound (L := row05L) (sq := row05H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row06L`. -/
theorem row06_regime : Regime (memOf (castL row06L)) (castL row06L) :=
  regimeChk_sound (L := row06L) (sq := row06H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row07L`. -/
theorem row07_regime : Regime (memOf (castL row07L)) (castL row07L) :=
  regimeChk_sound (L := row07L) (sq := row07H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row08L`. -/
theorem row08_regime : Regime (memOf (castL row08L)) (castL row08L) :=
  regimeChk_sound (L := row08L) (sq := row08H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row09L`. -/
theorem row09_regime : Regime (memOf (castL row09L)) (castL row09L) :=
  regimeChk_sound (L := row09L) (sq := row09H) (by decide +kernel)

/-- Regime conditions (A1), (A3) to (A7) of the configuration `row10L`. -/
theorem row10_regime : Regime (memOf (castL row10L)) (castL row10L) :=
  regimeChk_sound (L := row10L) (sq := row10H) (by decide +kernel)

end U09T2
