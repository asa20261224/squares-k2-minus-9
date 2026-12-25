import SqCover.K36.Data
/-! The tests of the table for `K = 36`. -/
namespace SqCover
theorem tab36 : tabOK T36 = true := by native_decide
theorem lin36 : linOK T36 = true := by native_decide
theorem mass36 : massOK T36 1287 = true := by native_decide
theorem side36 : T36.K = 36 := by native_decide
end SqCover
