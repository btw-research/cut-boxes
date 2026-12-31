import Optimum.SolverRound

/-!
# Executable optimizer using a single integer square root

A lower candidate and one stopping comparison select the exact sum.
Only the corner simplex needs to be subtracted from the full box.
-/
namespace Optimum.CornerSolver

def grid (n : ℕ) : ℕ :=
  let t := n+8
  (81*t + Nat.sqrt (54*t^2))/241

def fastChoice (n : ℕ) : ℕ :=
  let b := grid n - 3
  if n/2 ≤ b ∨ stop n b then b else b+1

def quick (n : ℕ) : ℕ :=
  let s := fastChoice n
  (s/3+1)*((s+1)/3+1)*((s+2)/3+1) - simplex (3*s-n)

theorem centre_closed (n : ℕ) :
    241*centre n = (81+9*rho)*((n:ℝ)+8) := by
  have h : 9-rho ≠ 0 := by linarith [rho_range.2]
  apply mul_right_cancel₀ h
  linear_combination 241 * centre_mul n + 9*((n:ℝ)+8) * rho_sq

theorem grid_spec (n : ℕ) :
    (grid n:ℝ) ≤ centre n ∧ centre n < (grid n:ℝ)+1 := by
  let t := n+8
  let z := Nat.sqrt (54*t^2)
  have h₀ : z*z ≤ 54*t^2 := Nat.sqrt_le _
  have h₁ : 54*t^2 < (z+1)^2 := Nat.lt_succ_sqrt' _
  have h0 : (z:ℝ)*z ≤ 54*(t:ℝ)^2 := by exact_mod_cast h₀
  have h1 : 54*(t:ℝ)^2 < ((z:ℝ)+1)^2 := by exact_mod_cast h₁
  have hr : (9*rho*(t:ℝ))^2 = 54*(t:ℝ)^2 := by rw [mul_pow,mul_pow,rho_sq]; ring
  have hp : 0 ≤ 9*rho*(t:ℝ) := by
    have : 0 < rho := by linarith [rho_range.1]
    positivity
  have hl : (z:ℝ) ≤ 9*rho*(t:ℝ) :=
    le_of_sq_le_sq (by rw [hr, sq (z:ℝ)]; exact h0) hp
  have hu : 9*rho*(t:ℝ) < (z:ℝ)+1 :=
    lt_of_not_ge fun he => not_le_of_gt h1 ((pow_le_pow_left₀ (by positivity) he 2).trans_eq hr)
  have h₂ : 241 * grid n ≤ 81*t+z := Nat.mul_div_le _ _
  have h₃ : 81*t+z+1 ≤ 241*(grid n+1) := by
    change 81*t+z+1 ≤ 241*((81*t+z)/241+1)
    omega
  have h2 : 241*(grid n:ℝ) ≤ 81*(t:ℝ)+z := by exact_mod_cast h₂
  have h3 : 81*(t:ℝ)+z+1 ≤ 241*((grid n:ℝ)+1) := by exact_mod_cast h₃
  have hc : 241*centre n = (81+9*rho)*(t:ℝ) := by simpa [t] using centre_closed n
  constructor <;> linarith

theorem grid_bracket (n : ℕ) :
    grid n ≤ choice n + 3 ∧ choice n + 3 ≤ grid n + 1 := by
  obtain ⟨_,hs,hmin⟩ := choice_spec n
  obtain ⟨hl,hu⟩ := grid_spec n
  constructor
  · by_contra! hh
    have hh' : (choice n:ℝ)+4 ≤ (grid n:ℝ) := by exact_mod_cast (show choice n+4 ≤ grid n by omega)
    rcases hs with h|h
    · have hm : n ≤ 2 * choice n + 1 := by omega
      have hn : (n:ℝ) ≤ 2*(choice n:ℝ)+1 := by exact_mod_cast hm
      have hb : 8*centre n < 3*((n:ℝ)+8) := by
        have hp : 0 < centre n := by linarith [Nat.cast_nonneg (α := ℝ) (choice n)]
        nlinarith [centre_mul n,rho_range.2]
      linarith [Nat.cast_nonneg (α := ℝ) (choice n)]
    · exact not_stop_before n _ (hh'.trans hl) h
  · by_contra! hh
    by_cases hc : choice n = 0
    · have hg : grid n < 2 := by omega
      have hg' : (grid n:ℝ) < 2 := by exact_mod_cast hg
      have hr : (81+9*rho)*((n:ℝ)+8) > 2*241 := by
        nlinarith [rho_range.1, Nat.cast_nonneg (α := ℝ) n]
      have hgg : (grid n:ℝ) ≤ 1 := by exact_mod_cast (show grid n ≤ 1 by omega)
      linarith [centre_closed n]
    · have hg : (grid n:ℝ)+1 ≤ (↑(choice n-1:ℕ):ℝ)+3 := by
        exact_mod_cast (show grid n+1 ≤ choice n-1+3 by omega)
      have := hmin _ (stop_after n _ (hu.le.trans hg))
      omega

theorem fastChoice_eq (n : ℕ) : fastChoice n = choice n := by
  have hb := grid_bracket n
  obtain ⟨hn,hstop,hmin⟩ := choice_spec n
  unfold fastChoice
  dsimp only
  split
  · rename_i h
    rcases h with h | h
    · omega
    · have := hmin _ h
      omega
  · rename_i h
    by_cases he : grid n - 3 = choice n
    · apply False.elim
      apply h
      rw [he]
      exact hstop.imp (fun e => e.ge) id
    · omega

theorem optimum_depth (n : ℕ) :
    -2 ≤ cut n (choice n) ∧ 3 * choice n ≤ n + choice n / 3 + 1 := by
  obtain ⟨_,hs,hmin⟩ := choice_spec n
  constructor
  · rcases hs with h | h | ⟨h,_⟩
    · unfold cut; omega
    · unfold cut; unfold late at h; omega
    · exact h
  · by_cases hz : choice n = 0
    · omega
    · have h : ¬ late n (choice n - 1) := by
        intro he
        have := hmin _ (Or.inl he)
        omega
      unfold late at h
      omega

/-- The first optimum always has at most a single missing corner. -/
theorem quick_eq_solve (n : ℕ) : quick n = solve n := by
  have hc := (choice_spec n).1
  have ht := (optimum_depth n).2
  let s := choice n
  have h := small_cut (s/3) ((s+1)/3) ((s+2)/3) (n-2*s)
    (by rw [thirds]; unfold s; omega) (by rw [thirds]; unfold s; omega)
    (by rw [thirds]; unfold s; omega)
  rw [thirds, show s-(n-2*s) = 3*s-n by unfold s; omega, ← six_simplex] at h
  have h₁ : ways (s/3) ((s+1)/3) ((s+2)/3) (n-2*s) + simplex (3*s-n) =
      (s/3+1)*((s+1)/3+1)*((s+2)/3+1) := by
    rw [← Nat.left_distrib, Nat.mul_assoc 6, Nat.mul_assoc 6] at h
    omega
  simp only [quick,fastChoice_eq,solve_value,value,balanced]
  exact Nat.sub_eq_of_eq_add h₁.symm

/-- The chosen widths and cap exhaust the allowance and attain the returned count. -/
theorem quick_witness (n : ℕ) :
    let s := fastChoice n
    2*(s/3 + (s+1)/3 + (s+2)/3) + (n-2*s) = n ∧
      ways (s/3) ((s+1)/3) ((s+2)/3) (n-2*s) = quick n := by
  dsimp only
  rw [fastChoice_eq, thirds, quick_eq_solve, solve_value]
  have h := (choice_spec n).1
  exact ⟨by omega, rfl⟩

/-- The comparison ranges over all affordable boxes, even those with slack. -/
theorem quick_max (n a b c d : ℕ) (h : 2*(a+b+c)+d ≤ n) :
    ways a b c d ≤ quick n := by
  rw [quick_eq_solve, solve_value]
  apply le_trans _ (choice_optimal n (a+b+c) (by omega))
  apply le_trans (balance a b c d)
  unfold value balanced ways
  apply Finset.card_le_card
  intro p hp
  obtain ⟨ha,hb,hc,hd⟩ := mem_box.mp hp
  exact mem_box.mpr ⟨ha,hb,hc,by omega⟩

end Optimum.CornerSolver
