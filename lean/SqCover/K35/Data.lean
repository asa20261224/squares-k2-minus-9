import SqCheck.Tables
/-! The certificate for `K = 35`, `c = 9`.
SHA-256 of the file: b2bd3f5916c8f34e8af41d91a14e98ca5d83fc5d900832d5fa4c4479a98fe4b5 -/
namespace SqCover
def cert35 : String := include_str ".." / ".." / "certificates" / "cover_k35.txt"
def T35 : Tab := ofFinite cert35
end SqCover
