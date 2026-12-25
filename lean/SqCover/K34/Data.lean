import SqCheck.Tables
/-! The certificate for `K = 34`, `c = 9`.
SHA-256 of the file: 8c2290ad5210e5b78fbad5724938bda361a9e42fab9068f9546e7393ddf45c22 -/
namespace SqCover
def cert34 : String := include_str ".." / ".." / "certificates" / "cover_k34.txt"
def T34 : Tab := ofFinite cert34
end SqCover
