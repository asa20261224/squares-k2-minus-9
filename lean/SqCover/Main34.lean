import SqCover.Theorem
import SqCover.K34.Tests
import SqCover.K34.Row0
import SqCover.K34.Row1
import SqCover.K34.Row2
import SqCover.K34.Row3
import SqCover.K34.Row4
import SqCover.K34.Row5
import SqCover.K34.Row6
import SqCover.K34.Row7
import SqCover.K34.Row8
import SqCover.K34.Row9
import SqCover.K34.Row10
import SqCover.K34.Row11
import SqCover.K34.Row12
import SqCover.K34.Row13
import SqCover.K34.Row14
import SqCover.K34.Row15
import SqCover.K34.Row16
import SqCover.K34.Row17

/-! `s(34² - 9) = s(1147) = 34`. -/
namespace SqCover

theorem rows34 : ∀ J < T34.K / 2 + 1, checkRow T34 noSkip 200 J = true := by
  rw [side34]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row34_0
  | 1, _ => exact row34_1
  | 2, _ => exact row34_2
  | 3, _ => exact row34_3
  | 4, _ => exact row34_4
  | 5, _ => exact row34_5
  | 6, _ => exact row34_6
  | 7, _ => exact row34_7
  | 8, _ => exact row34_8
  | 9, _ => exact row34_9
  | 10, _ => exact row34_10
  | 11, _ => exact row34_11
  | 12, _ => exact row34_12
  | 13, _ => exact row34_13
  | 14, _ => exact row34_14
  | 15, _ => exact row34_15
  | 16, _ => exact row34_16
  | 17, _ => exact row34_17
  | J + 18, h => exact absurd h (by omega)

/-- The smallest square into which 1147 = 34² - 9 unit squares can be packed has side 34. -/
theorem s_1147 : IsLeast {S : ℝ | Packs 1147 S} 34 := by
  have := isLeast_of_tests (T := T34) (n := 1147) (by rw [side34]; norm_num) tab34 lin34 mass34 rows34
  rwa [side34] at this
end SqCover
