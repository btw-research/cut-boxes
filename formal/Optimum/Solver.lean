import Optimum.SolverGrowth

/-!
# Executable exact optimum for the irrational cut cube

The formulas need three fixed residue tests, each with at most one
integer square root, followed by eight simplex evaluations.
-/
namespace Optimum.CornerSolver

def closedCount (a b c d : ℕ) : ℕ :=
  ((simplex (d+1) : ℤ) - simplex (d-a) - simplex (d-b) - simplex (d-c)
    + simplex (d-a-b-1) + simplex (d-b-c-1) + simplex (d-c-a-1) -
    simplex (d-a-b-c-2)).toNat

theorem closedCount_eq (a b c d : ℕ) : closedCount a b c d = ways a b c d := by
  rw [closedCount,← ways_eq,Int.toNat_natCast]

def solve (n : ℕ) : ℕ :=
  let s := choice n
  closedCount (s/3) ((s+1)/3) ((s+2)/3) (n-2*s)

theorem solve_value (n : ℕ) : solve n = value n (choice n) :=
  closedCount_eq _ _ _ _

end Optimum.CornerSolver
