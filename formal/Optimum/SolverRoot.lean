import Optimum.SolverDefs

/-! Exact ceiling of the relevant root of a quadratic with leading coefficient 241. -/
namespace Optimum.CornerSolver

/-- Least nonnegative integer a with y ≤ a*m for m positive. -/
def up (y m : ℤ) : ℕ := ((y+m-1)/m).toNat

theorem up_le {m : ℤ} (hm : 0 < m) (y : ℤ) (a : ℕ) :
    up y m ≤ a ↔ y ≤ (a:ℤ)*m := by
  rw [up,Int.toNat_le,Int.ediv_le_iff_le_mul hm]
  omega

def quadratic (b c : ℤ) (a : ℕ) : ℤ := (241*(a:ℤ)+b)*a+c

def ceilingRoot (D : ℤ) : ℤ := (Nat.sqrt (D-1).toNat:ℤ)+1

private theorem ceilingRoot_le {D : ℤ} (hD : 0 < D) (x : ℤ) :
    ceilingRoot D ≤ x ↔ 0 ≤ x ∧ D ≤ x^2 := by
  by_cases hx : 0 ≤ x
  · have h : ceilingRoot D ≤ x ↔ Nat.sqrt (D-1).toNat < x.toNat := by
      unfold ceilingRoot
      omega
    rw [h,Nat.sqrt_lt',and_iff_right hx]
    rw [← Int.ofNat_lt, Nat.cast_pow, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (by omega)]
    omega
  · unfold ceilingRoot
    omega

def firstRoot (b c : ℤ) (l : ℕ) : ℕ :=
  if 0 ≤ quadratic b c l then l
  else up (ceilingRoot (b^2-964*c)-b) 482

private theorem root_iff {b c : ℤ} {l : ℕ} (hl : quadratic b c l < 0)
    (a : ℕ) (ha : l ≤ a) : firstRoot b c l ≤ a ↔ 0 ≤ quadratic b c a := by
  let D := b^2-964*c
  let X := fun i : ℕ => (i:ℤ)*482+b
  have hid (i : ℕ) : (X i)^2 = D + 964*quadratic b c i := by
    unfold D X quadratic
    ring
  have hD : 0 < D := by linarith only [hid l,hl,sq_nonneg (X l)]
  have hinc : X l ≤ X a := by unfold X; omega
  rw [firstRoot,if_neg (not_le_of_gt hl),up_le (by decide),sub_le_iff_le_add,
    ceilingRoot_le hD]
  change 0 ≤ X a ∧ D ≤ (X a)^2 ↔ _
  constructor
  · intro h
    linarith only [hid a,h.2]
  · intro h
    refine ⟨?_,by linarith only [hid a,h]⟩
    by_contra! hneg
    nlinarith only [h,hl,hid a,hid l,hinc,hneg]

/-- Even if the lower endpoint is past both roots, the test returns it. -/
theorem firstRoot_spec (b c : ℤ) (l : ℕ) :
    l ≤ firstRoot b c l ∧ 0 ≤ quadratic b c (firstRoot b c l) ∧
    ∀ a : ℕ, l ≤ a → 0 ≤ quadratic b c a → firstRoot b c l ≤ a := by
  rcases le_or_gt 0 (quadratic b c l) with h | h
  · rw [firstRoot,if_pos h]
    exact ⟨le_rfl,h,fun _ hl _ => hl⟩
  have hle := (root_iff h l le_rfl).not.mpr (not_le_of_gt h)
  have hs := le_of_lt (lt_of_not_ge hle)
  exact ⟨hs,(root_iff h _ hs).mp le_rfl,fun a ha => (root_iff h a ha).mpr⟩

end Optimum.CornerSolver
