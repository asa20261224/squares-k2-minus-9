import SqCheck.Tables
/-! The table of a pattern from its certificate file. As in `SqCheck.Tables`, nothing about this file has to be trusted or proved. -/
namespace SqCover

/-- the table for `K` from a certificate file `COVER L 12 sc …`: blocks `B a b` for the classes `b ≤ a ≤ L` with 144 area densities and the densities on
the lines `x = 12 a` and `y = 12 b`. The class of a row or column of unit cells is its distance to the closer wall, at most `L`. -/
def ofPattern (L K : Nat) (s : String) : Tab :=
  let d := digits s
  let sc := d.getD 2 0
  let n := 12 * K
  let base (a b : Nat) := 3 + 170 * (a * (a + 1) / 2 + b) + 2
  let area (a b u v : Nat) := if b ≤ a then d.getD (base a b + 12 * u + v) 0 else d.getD (base b a + 12 * v + u) 0
  let line (a b v : Nat) := if b ≤ a then d.getD (base a b + 144 + v) 0 else d.getD (base b a + 156 + v) 0
  let cl (i : Nat) := min (min (i / 12) (K - 1 - i / 12)) L
  let off (i : Nat) := if i / 12 ≤ K - 1 - i / 12 then i % 12 else 11 - i % 12
  let c (i : Nat) := min (i - OFF) (n - 1)   -- shifted cell to cell, clamped
  let out (i : Nat) := decide (i < OFF ∨ n + OFF ≤ i)
  mkTab K sc (n + 2 * OFF)
    (fun i k => let v := area (cl (c i)) (cl (c k)) (off (c i)) (off (c k)); if out i || out k then max v (2 * sc) else v)
    (fun I k => if I = 0 ∨ K ≤ I then 0 else if out k then 12 * sc else 12 * line (min (min I (K - I)) L) (cl (c k)) (off (c k)))
end SqCover
