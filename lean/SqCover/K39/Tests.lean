import SqWall.PerCheck
import SqCover.K39.Data
/-! The tests of the table for `K = 39`. -/
namespace SqCover
theorem tab39 : tabOK T39 = true := by native_decide
theorem lin39 : linOK T39 = true := by native_decide
theorem per39 : perOK T39 18 = true := by native_decide
theorem mid39 : midOK T39 18 = true := by native_decide
theorem tot39 : totOK T39 18 9 = true := by native_decide
theorem near39 : ∀ j < 18, rowOK T39 1100 j = true := by native_decide
end SqCover
