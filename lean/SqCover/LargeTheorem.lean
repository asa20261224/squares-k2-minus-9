import SqCover.Reduce
import SqCover.Total
import SqCover.PerSound
/-! The main theorem for all `K ≥ 2 L + 2`: finitely many tests of a pattern with `L` rows of unit cells along the walls are enough. All tests are made in the table for `K = 2 L + 3`. -/
namespace SqCover

/-- If all tests of the pattern succeed, then for every `K ≥ 2 L + 2` the smallest square into which `K² - c` unit squares can be packed has side `K`.
`L` is the number of rows of unit cells along the walls. `M` and `tP` give the largest slope that is left to `strip_place`: it is `tP / 2²⁴`, at most `1 / M` and at most `1 / 1100`. -/
theorem isLeast_large {T : Tab} {L c M tP m : ℕ} (hL : 1 ≤ L) (M0 : 0 < M) (tP0 : 1100 * tP ≤ 2 ^ 24) (tP1 : M * tP ≤ 2 ^ 24)
    (h1 : tabOK T = true) (h2 : linOK T = true) (h3 : perOK T L = true) (h4 : midOK T L = true) (h5 : totOK T L c = true)
    (h6 : ∀ j < L, rowOK T M j = true) (h7 : ∀ J < L + 2, checkRow T (ruleP L tP) m J = true) {K : ℕ} (hK : 2 * L + 2 ≤ K) :
    IsLeast {S : ℝ | Packs (K ^ 2 - c) S} K := by
  obtain ⟨h, hy⟩ := tabOK_sound h1 h2
  have P := perOK_sound h3
  have C := midOK_sound h4
  have W : Wall L T := wall_of_tests h P M0 (by omega) (by omega) (fun j hj => rowOK_sound (h6 j hj)) (n := m) (fun J hJ J' hJ' => by
    have := h7 J hJ
    simp only [checkRow, List.all_eq_true, List.mem_range, P.K] at this
    exact this J' (by omega))
  refine ⟨packs_grid (Nat.sub_le _ _), fun S hS => ?_⟩
  exact packing_bound (T := tabK L T K) (tabK_sym hy P.K K) (quarterK hy P.K C W hK) (totalK hL hy P.K C h5 hK) hS
end SqCover
