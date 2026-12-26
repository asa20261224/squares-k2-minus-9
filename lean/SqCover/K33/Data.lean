import SqCheck.Tables
/-! The certificate for `K = 33`, `c = 9`.
SHA-256 of the file: 95090d68cc21a4bcae56a232b88d11ee5e955cea5f113afe94d45a6ae480c6da -/
namespace SqCover
def cert33 : String := include_str ".." / ".." / "certificates" / "cover_k33.txt"
def T33 : Tab := ofFinite cert33
end SqCover
