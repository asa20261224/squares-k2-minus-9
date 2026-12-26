import SqCover.Theorem
import SqCover.K33.Tests
import SqCover.K33.Row0
import SqCover.K33.Row1
import SqCover.K33.Row2
import SqCover.K33.Row3
import SqCover.K33.Row4
import SqCover.K33.Row5
import SqCover.K33.Row6
import SqCover.K33.Row7
import SqCover.K33.Row8
import SqCover.K33.Row9
import SqCover.K33.Row10
import SqCover.K33.Row11
import SqCover.K33.Row12
import SqCover.K33.Row13
import SqCover.K33.Row14
import SqCover.K33.Row15
import SqCover.K33.Row16

/-! `s(33² - 9) = s(1080) = 33`. -/
namespace SqCover

theorem rows33 : ∀ J < T33.K / 2 + 1, checkRow T33 noSkip 200 J = true := by
  rw [side33]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row33_0
  | 1, _ => exact row33_1
  | 2, _ => exact row33_2
  | 3, _ => exact row33_3
  | 4, _ => exact row33_4
  | 5, _ => exact row33_5
  | 6, _ => exact row33_6
  | 7, _ => exact row33_7
  | 8, _ => exact row33_8
  | 9, _ => exact row33_9
  | 10, _ => exact row33_10
  | 11, _ => exact row33_11
  | 12, _ => exact row33_12
  | 13, _ => exact row33_13
  | 14, _ => exact row33_14
  | 15, _ => exact row33_15
  | 16, _ => exact row33_16
  | J + 17, h => exact absurd h (by omega)

/-- The smallest square into which 1080 = 33² - 9 unit squares can be packed has side 33. -/
theorem s_1080 : IsLeast {S : ℝ | Packs 1080 S} 33 := by
  have := isLeast_of_tests (T := T33) (n := 1080) (by rw [side33]; norm_num) tab33 lin33 mass33 rows33
  rwa [side33] at this
end SqCover
