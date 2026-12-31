import Optimum.SolverDefs

/-!
# Balancing the sides of an integer box with a sum cap

A transfer from the longest to the shortest side sends the lost face
into the new face and fixes every other point. This preserves the width
sum and cannot increase any point's coordinate sum.
-/

namespace Optimum.CornerSolver
open Finset

theorem rotate (a b c d : ℕ) : ways a b c d = ways b c a d := by
  apply card_bij (fun p _ => (p.2.1, p.2.2, p.1))
  · rintro ⟨x, y, z⟩ h
    simp only [mem_box] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2.2, h.1, h.2.1⟩
  · rintro ⟨y, z, x⟩ h
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [mem_box] at h ⊢
    omega

private theorem swap_last (a b c d : ℕ) : ways a b c d = ways a c b d := by
  apply card_bij (fun p _ => (p.1, p.2.2, p.2.1))
  · rintro ⟨x, y, z⟩ h
    simp only [mem_box] at h ⊢
    omega
  · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2, h.2.1⟩
  · rintro ⟨x, z, y⟩ h
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [mem_box] at h ⊢
    omega

/-- Keep all points below the lost face. The point (x,y,c) moves
to (a+1,y,x), whose sum is at most that of the original point. -/
private theorem transfer {a b c d : ℕ} (hac : a + 2 ≤ c) :
    ways a b c d ≤ ways (a+1) b (c-1) d := by
  apply card_le_card_of_injOn
    (fun p : ℕ × ℕ × ℕ => if p.2.2 = c then (a+1, p.2.1, p.1) else p)
  · rintro ⟨x, y, z⟩ h
    by_cases hz : z = c <;> simp [hz] at h ⊢ <;> omega
  · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' he
    simp only [mem_coe, mem_box] at h h'
    by_cases hz : z = c <;> by_cases hz' : z' = c <;>
      simp [hz, hz'] at he ⊢ <;> omega

/-- After a transfer, only ties at the shortest or longest side can
require reordering. In every case the new spread is smaller. -/
private theorem balance_sorted (a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ways a b c d ≤ balanced (a+b+c) d := by
  by_cases hac : a+2 ≤ c
  · apply (transfer hac).trans
    by_cases h : a = b
    · subst b
      rw [rotate (a+1) a (c-1), swap_last a (c-1) (a+1)]
      exact (balance_sorted a (a+1) (c-1) d (by omega) (by omega)).trans_eq
        (congrArg (fun s => balanced s d) (by omega))
    by_cases h' : b = c
    · subst b
      rw [swap_last (a+1) c (c-1)]
      exact (balance_sorted (a+1) (c-1) c d (by omega) (by omega)).trans_eq
        (congrArg (fun s => balanced s d) (by omega))
    exact (balance_sorted (a+1) b (c-1) d (by omega) (by omega)).trans_eq
      (congrArg (fun s => balanced s d) (by omega))
  · unfold balanced
    rw [show (a+b+c)/3 = a by omega, show (a+b+c+1)/3 = b by omega,
      show (a+b+c+2)/3 = c by omega]
termination_by c - a
decreasing_by all_goals omega

private theorem balance_smallest (a b c d : ℕ) (hab : a ≤ b) (hac : a ≤ c) :
    ways a b c d ≤ balanced (a+b+c) d := by
  rcases le_total b c with hbc | hcb
  · exact balance_sorted a b c d hab hbc
  · rw [swap_last, show a+b+c = a+c+b by omega]
    exact balance_sorted a c b d hac hcb

/-- At fixed total width, the balanced box maximizes the capped count. -/
theorem balance (a b c d : ℕ) : ways a b c d ≤ balanced (a+b+c) d := by
  by_cases ha : a ≤ b ∧ a ≤ c
  · exact balance_smallest a b c d ha.1 ha.2
  by_cases hb : b ≤ c
  · rw [rotate, show a+b+c = b+c+a by omega]
    exact balance_smallest b c a d hb (by omega)
  · rw [← rotate c a b d, show a+b+c = c+a+b by omega]
    exact balance_smallest c a b d (by omega) (by omega)

end Optimum.CornerSolver
