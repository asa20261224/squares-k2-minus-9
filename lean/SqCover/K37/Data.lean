import SqCheck.Tables
/-! The certificate for `K = 37`, `c = 9`.
SHA-256 of the file: 61e7b5e9bab94fafd9e1cdf76c5612c1686c646c46790e863e74a61cbf3f78f3 -/
namespace SqCover
def cert37 : String := include_str ".." / ".." / "certificates" / "cover_k37.txt"
def T37 : Tab := ofFinite cert37
end SqCover
