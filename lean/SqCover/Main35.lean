import SqCover.Theorem
import SqCover.K35.Tests
import SqCover.K35.Row0
import SqCover.K35.Row1
import SqCover.K35.Row2
import SqCover.K35.Row3
import SqCover.K35.Row4
import SqCover.K35.Row5
import SqCover.K35.Row6
import SqCover.K35.Row7
import SqCover.K35.Row8
import SqCover.K35.Row9
import SqCover.K35.Row10
import SqCover.K35.Row11
import SqCover.K35.Row12
import SqCover.K35.Row13
import SqCover.K35.Row14
import SqCover.K35.Row15
import SqCover.K35.Row16
import SqCover.K35.Row17

/-! `s(35² - 9) = s(1216) = 35`. -/
namespace SqCover

theorem rows35 : ∀ J < T35.K / 2 + 1, checkRow T35 noSkip 200 J = true := by
  rw [side35]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row35_0
  | 1, _ => exact row35_1
  | 2, _ => exact row35_2
  | 3, _ => exact row35_3
  | 4, _ => exact row35_4
  | 5, _ => exact row35_5
  | 6, _ => exact row35_6
  | 7, _ => exact row35_7
  | 8, _ => exact row35_8
  | 9, _ => exact row35_9
  | 10, _ => exact row35_10
  | 11, _ => exact row35_11
  | 12, _ => exact row35_12
  | 13, _ => exact row35_13
  | 14, _ => exact row35_14
  | 15, _ => exact row35_15
  | 16, _ => exact row35_16
  | 17, _ => exact row35_17
  | J + 18, h => exact absurd h (by omega)

/-- The smallest square into which 1216 = 35² - 9 unit squares can be packed has side 35. -/
theorem s_1216 : IsLeast {S : ℝ | Packs 1216 S} 35 := by
  have := isLeast_of_tests (T := T35) (n := 1216) (by rw [side35]; norm_num) tab35 lin35 mass35 rows35
  rwa [side35] at this
end SqCover
