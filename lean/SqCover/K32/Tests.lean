import SqCover.K32.Data
/-! The tests of the table for `K = 32`. -/
namespace SqCover
theorem tab32 : tabOK T32 = true := by native_decide
theorem lin32 : linOK T32 = true := by native_decide
theorem mass32 : massOK T32 1015 = true := by native_decide
theorem side32 : T32.K = 32 := by native_decide
end SqCover
