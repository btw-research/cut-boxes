import Optimum.Solver

/-!
# Two adjacent integer sums and one square root

The continuous optimum, with the half-unit shift, identifies the only
two sums needed to recover the first discrete optimum at every budget.
-/

noncomputable section
namespace Optimum.CornerSolver
def a₀ : ℝ := 1 / (9 - Real.sqrt (2/3))

def rho : ℝ := Real.sqrt (2/3)
def centre (n : ℕ) : ℝ := 3*a₀*((n:ℝ)+8)

theorem rho_sq : rho^2 = 2/3 := Real.sq_sqrt (by norm_num)

theorem rho_range : 4/5 < rho ∧ rho < 1 := by
  have h : 0 ≤ rho := Real.sqrt_nonneg _
  constructor <;> nlinarith [rho_sq]

theorem centre_mul (n : ℕ) : centre n * (9-rho) = 3*((n:ℝ)+8) := by
  have hn : 0 < 9-rho := by linarith [rho_range.2]
  unfold centre
  rw [show a₀ = 1/(9-rho) by rfl]
  field_simp

private theorem gain_interval (s : ℕ) :
    ((s:ℝ)+3)^2 ≤ 9*(gain s : ℝ) ∧ 9*(gain s : ℝ) ≤ ((s:ℝ)+4)^2 := by
  have aux (a r : ℕ) (hr : r < 3) :
      ((↑(3*a+r):ℝ)+3)^2 ≤ 9*(gain (3*a+r) : ℝ) ∧
      9*(gain (3*a+r) : ℝ) ≤ ((↑(3*a+r):ℝ)+4)^2 := by
    rw [gain_residue a r hr]
    interval_cases r <;> push_cast <;> constructor <;> nlinarith
  simpa only [Nat.div_add_mod] using aux (s/3) (s%3) (by omega)

private theorem after_loss {L k : ℝ} (hL : 3 ≤ L) (h : rho*L ≤ 3*k) :
    2*(L+1)^2 < 9*(3*(k-1)^2+15*(k-1)+20) := by
  have h₀ : 4/5*L < rho*L := mul_lt_mul_of_pos_right rho_range.1 (by linarith)
  have h₁ : (rho*L)^2 ≤ (3*k)^2 := by
    apply pow_le_pow_left₀ (by linarith) h
  rw [mul_pow, rho_sq] at h₁
  nlinarith

private theorem before_loss {L k : ℝ} (hL : 3 ≤ L) (hk : -1 ≤ k)
    (h : 3*(k+3) ≤ rho*(L+1)) :
    9*(3*(k-1)^2+15*(k-1)+20) < 2*L^2 := by
  let y := rho*(L+1)/3
  have hy : k+3 ≤ y := by unfold y; linarith
  have h₀ : 4/5*(L+1) < 3*y := by
    have := mul_lt_mul_of_pos_right rho_range.1 (show 0 < L+1 by linarith)
    unfold y
    linarith
  have hsq : y^2 = 2*(L+1)^2/27 := by
    rw [show y = _ by rfl, div_pow, mul_pow, rho_sq]
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+(k+3)-3 by linarith)]

/-- Any candidate sum on or to the right of the real optimum has stopped. -/
theorem stop_after (n s : ℕ) (h : centre n ≤ (s:ℝ)+3) : stop n s := by
  have ht : rho*((s:ℝ)+3) ≤ 3*((3*(s:ℝ)-n)+1) := by
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 9-rho by linarith [rho_range.2])
    rw [centre_mul] at hm
    linarith
  right
  constructor
  · have h0 := mul_nonneg (show 0 ≤ rho by linarith [rho_range.1]) (show 0 ≤ (s:ℝ)+3 by positivity)
    have : (-2:ℝ) ≤ 3*(s:ℝ)-n := by linarith
    unfold cut
    exact_mod_cast this
  · apply (Int.cast_le (R := ℝ)).mp
    unfold loss2 cut
    push_cast
    have := after_loss (by simp : (3:ℝ) ≤ (s:ℝ)+3) ht
    nlinarith [(gain_interval s).2]

/-- Strict increase if even the next sum lies on the left. -/
theorem not_stop_before (n s : ℕ) (h : (s:ℝ)+4 ≤ centre n) : ¬ stop n s := by
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 9-rho by linarith [rho_range.2])
  rw [centre_mul] at hm
  rintro (hl | ⟨ht,hg⟩)
  · have h₁ : 3*n ≤ 8*s+6 := by unfold late at hl; omega
    have h₂ : 3*(n:ℝ) ≤ 8*(s:ℝ)+6 := by exact_mod_cast h₁
    nlinarith [rho_range.2]
  · have ht' : (-2:ℝ) ≤ 3*(s:ℝ)-n := by unfold cut at ht; exact_mod_cast ht
    have hg' := (Int.cast_le (R := ℝ)).mpr hg
    unfold loss2 cut at hg'
    push_cast at hg'
    have := before_loss (L := (s:ℝ)+3) (k := 3*(s:ℝ)-n+1)
      (by simp) (by linarith) (by linarith)
    nlinarith [(gain_interval s).1]

end Optimum.CornerSolver
