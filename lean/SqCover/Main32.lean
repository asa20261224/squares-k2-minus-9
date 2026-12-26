import SqCover.Theorem
import SqCover.K32.Tests
import SqCover.K32.Row0
import SqCover.K32.Row1
import SqCover.K32.Row2
import SqCover.K32.Row3
import SqCover.K32.Row4
import SqCover.K32.Row5
import SqCover.K32.Row6
import SqCover.K32.Row7
import SqCover.K32.Row8
import SqCover.K32.Row9
import SqCover.K32.Row10
import SqCover.K32.Row11
import SqCover.K32.Row12
import SqCover.K32.Row13
import SqCover.K32.Row14
import SqCover.K32.Row15
import SqCover.K32.Row16

/-! `s(32² - 9) = s(1015) = 32`. -/
namespace SqCover

theorem rows32 : ∀ J < T32.K / 2 + 1, checkRow T32 noSkip 200 J = true := by
  rw [side32]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row32_0
  | 1, _ => exact row32_1
  | 2, _ => exact row32_2
  | 3, _ => exact row32_3
  | 4, _ => exact row32_4
  | 5, _ => exact row32_5
  | 6, _ => exact row32_6
  | 7, _ => exact row32_7
  | 8, _ => exact row32_8
  | 9, _ => exact row32_9
  | 10, _ => exact row32_10
  | 11, _ => exact row32_11
  | 12, _ => exact row32_12
  | 13, _ => exact row32_13
  | 14, _ => exact row32_14
  | 15, _ => exact row32_15
  | 16, _ => exact row32_16
  | J + 17, h => exact absurd h (by omega)

/-- The smallest square into which 1015 = 32² - 9 unit squares can be packed has side 32. -/
theorem s_1015 : IsLeast {S : ℝ | Packs 1015 S} 32 := by
  have := isLeast_of_tests (T := T32) (n := 1015) (by rw [side32]; norm_num) tab32 lin32 mass32 rows32
  rwa [side32] at this
end SqCover
