import SqCheck.Tables
/-! The certificate for `K = 36`, `c = 9`.
SHA-256 of the file: baf5d3e901c5f383d546ba81b7436a30ba44d84c9983380e808c4a7adc8a63fa -/
namespace SqCover
def cert36 : String := include_str ".." / ".." / "certificates" / "cover_k36.txt"
def T36 : Tab := ofFinite cert36
end SqCover
