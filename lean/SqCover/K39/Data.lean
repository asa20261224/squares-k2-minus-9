import SqWall.Pattern
/-! The certificate for all `K ≥ 38` with `c = 9`: a pattern for the unit cells of the classes 0, …, 18, and the table that it gives for `K = 39`.
SHA-256 of the file: 21221da2e7aa658e97f1c7dca6bc50461cf09bc59fa7f1fcd4bf5d085af5d178 -/
namespace SqCover
def cert39 : String := include_str ".." / ".." / "certificates" / "cover_c9.txt"
def T39 : Tab := ofPattern 18 39 cert39
end SqCover
