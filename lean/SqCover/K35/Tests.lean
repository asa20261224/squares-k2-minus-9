import SqCover.K35.Data
/-! The tests of the table for `K = 35`. -/
namespace SqCover
theorem tab35 : tabOK T35 = true := by native_decide
theorem lin35 : linOK T35 = true := by native_decide
theorem mass35 : massOK T35 1216 = true := by native_decide
theorem side35 : T35.K = 35 := by native_decide
end SqCover
