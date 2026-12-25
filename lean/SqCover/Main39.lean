import SqCover.LargeTheorem
import SqCover.K39.Tests
import SqCover.K39.Row0
import SqCover.K39.Row1
import SqCover.K39.Row2
import SqCover.K39.Row3
import SqCover.K39.Row4
import SqCover.K39.Row5
import SqCover.K39.Row6
import SqCover.K39.Row7
import SqCover.K39.Row8
import SqCover.K39.Row9
import SqCover.K39.Row10
import SqCover.K39.Row11
import SqCover.K39.Row12
import SqCover.K39.Row13
import SqCover.K39.Row14
import SqCover.K39.Row15
import SqCover.K39.Row16
import SqCover.K39.Row17
import SqCover.K39.Row18
import SqCover.K39.Row19

/-! `s(k² - 9) = k` for all `k ≥ 38`. All computations take place in the table for `K = 39`. -/
namespace SqCover

theorem rows39 : ∀ J < 20, checkRow T39 (ruleP 18 15252) 200 J = true := by
  intro J hJ
  match J, hJ with
  | 0, _ => exact row39_0
  | 1, _ => exact row39_1
  | 2, _ => exact row39_2
  | 3, _ => exact row39_3
  | 4, _ => exact row39_4
  | 5, _ => exact row39_5
  | 6, _ => exact row39_6
  | 7, _ => exact row39_7
  | 8, _ => exact row39_8
  | 9, _ => exact row39_9
  | 10, _ => exact row39_10
  | 11, _ => exact row39_11
  | 12, _ => exact row39_12
  | 13, _ => exact row39_13
  | 14, _ => exact row39_14
  | 15, _ => exact row39_15
  | 16, _ => exact row39_16
  | 17, _ => exact row39_17
  | 18, _ => exact row39_18
  | 19, _ => exact row39_19
  | J + 20, h => exact absurd h (by omega)

/-- For every `k ≥ 38` the smallest square into which `k² - 9` unit squares can be packed has side `k`. -/
theorem s_large_9 {k : ℕ} (hk : 38 ≤ k) : IsLeast {S : ℝ | Packs (k ^ 2 - 9) S} k :=
  isLeast_large (L := 18) (M := 1100) (tP := 15252) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab39 lin39 per39 mid39 tot39 near39 rows39 hk
end SqCover
