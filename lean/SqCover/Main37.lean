import SqCover.Theorem
import SqCover.K37.Tests
import SqCover.K37.Row0
import SqCover.K37.Row1
import SqCover.K37.Row2
import SqCover.K37.Row3
import SqCover.K37.Row4
import SqCover.K37.Row5
import SqCover.K37.Row6
import SqCover.K37.Row7
import SqCover.K37.Row8
import SqCover.K37.Row9
import SqCover.K37.Row10
import SqCover.K37.Row11
import SqCover.K37.Row12
import SqCover.K37.Row13
import SqCover.K37.Row14
import SqCover.K37.Row15
import SqCover.K37.Row16
import SqCover.K37.Row17
import SqCover.K37.Row18

/-! `s(37² - 9) = s(1360) = 37`. -/
namespace SqCover

theorem rows37 : ∀ J < T37.K / 2 + 1, checkRow T37 noSkip 200 J = true := by
  rw [side37]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row37_0
  | 1, _ => exact row37_1
  | 2, _ => exact row37_2
  | 3, _ => exact row37_3
  | 4, _ => exact row37_4
  | 5, _ => exact row37_5
  | 6, _ => exact row37_6
  | 7, _ => exact row37_7
  | 8, _ => exact row37_8
  | 9, _ => exact row37_9
  | 10, _ => exact row37_10
  | 11, _ => exact row37_11
  | 12, _ => exact row37_12
  | 13, _ => exact row37_13
  | 14, _ => exact row37_14
  | 15, _ => exact row37_15
  | 16, _ => exact row37_16
  | 17, _ => exact row37_17
  | 18, _ => exact row37_18
  | J + 19, h => exact absurd h (by omega)

/-- The smallest square into which 1360 = 37² - 9 unit squares can be packed has side 37. -/
theorem s_1360 : IsLeast {S : ℝ | Packs 1360 S} 37 := by
  have := isLeast_of_tests (T := T37) (n := 1360) (by rw [side37]; norm_num) tab37 lin37 mass37 rows37
  rwa [side37] at this
end SqCover
