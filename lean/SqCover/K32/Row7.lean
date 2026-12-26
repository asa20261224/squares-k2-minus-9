import SqCover.K32.Data
namespace SqCover
set_option maxHeartbeats 0 in
theorem row32_7 : checkRow T32 noSkip 200 7 = true := by native_decide
end SqCover
