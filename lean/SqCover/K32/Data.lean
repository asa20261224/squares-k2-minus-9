import SqCheck.Tables
/-! The certificate for `K = 32`, `c = 9`.
SHA-256 of the file: aac4b10e8e9469bb915560ad5a49a8e992e70085aecd4018ae4c6f66570c715a -/
namespace SqCover
def cert32 : String := include_str ".." / ".." / "certificates" / "cover_k32.txt"
def T32 : Tab := ofFinite cert32
end SqCover
