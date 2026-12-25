import SqCover.K34.Data
/-! The tests of the table for `K = 34`. -/
namespace SqCover
theorem tab34 : tabOK T34 = true := by native_decide
theorem lin34 : linOK T34 = true := by native_decide
theorem mass34 : massOK T34 1147 = true := by native_decide
theorem side34 : T34.K = 34 := by native_decide
end SqCover
