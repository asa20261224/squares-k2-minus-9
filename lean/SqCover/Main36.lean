import SqCover.Theorem
import SqCover.K36.Tests
import SqCover.K36.Row0
import SqCover.K36.Row1
import SqCover.K36.Row2
import SqCover.K36.Row3
import SqCover.K36.Row4
import SqCover.K36.Row5
import SqCover.K36.Row6
import SqCover.K36.Row7
import SqCover.K36.Row8
import SqCover.K36.Row9
import SqCover.K36.Row10
import SqCover.K36.Row11
import SqCover.K36.Row12
import SqCover.K36.Row13
import SqCover.K36.Row14
import SqCover.K36.Row15
import SqCover.K36.Row16
import SqCover.K36.Row17
import SqCover.K36.Row18

/-! `s(36² - 9) = s(1287) = 36`. -/
namespace SqCover

theorem rows36 : ∀ J < T36.K / 2 + 1, checkRow T36 noSkip 200 J = true := by
  rw [side36]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row36_0
  | 1, _ => exact row36_1
  | 2, _ => exact row36_2
  | 3, _ => exact row36_3
  | 4, _ => exact row36_4
  | 5, _ => exact row36_5
  | 6, _ => exact row36_6
  | 7, _ => exact row36_7
  | 8, _ => exact row36_8
  | 9, _ => exact row36_9
  | 10, _ => exact row36_10
  | 11, _ => exact row36_11
  | 12, _ => exact row36_12
  | 13, _ => exact row36_13
  | 14, _ => exact row36_14
  | 15, _ => exact row36_15
  | 16, _ => exact row36_16
  | 17, _ => exact row36_17
  | 18, _ => exact row36_18
  | J + 19, h => exact absurd h (by omega)

/-- The smallest square into which 1287 = 36² - 9 unit squares can be packed has side 36. -/
theorem s_1287 : IsLeast {S : ℝ | Packs 1287 S} 36 := by
  have := isLeast_of_tests (T := T36) (n := 1287) (by rw [side36]; norm_num) tab36 lin36 mass36 rows36
  rwa [side36] at this
end SqCover
