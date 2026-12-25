import SqCover.K37.Data
/-! The tests of the table for `K = 37`. -/
namespace SqCover
theorem tab37 : tabOK T37 = true := by native_decide
theorem lin37 : linOK T37 = true := by native_decide
theorem mass37 : massOK T37 1360 = true := by native_decide
theorem side37 : T37.K = 37 := by native_decide
end SqCover
