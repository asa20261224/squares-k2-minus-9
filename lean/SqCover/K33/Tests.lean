import SqCover.K33.Data
/-! The tests of the table for `K = 33`. -/
namespace SqCover
theorem tab33 : tabOK T33 = true := by native_decide
theorem lin33 : linOK T33 = true := by native_decide
theorem mass33 : massOK T33 1080 = true := by native_decide
theorem side33 : T33.K = 33 := by native_decide
end SqCover
