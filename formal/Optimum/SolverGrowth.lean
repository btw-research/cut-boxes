import Optimum.SolverCount
import Optimum.SolverStop
import Optimum.SolverChoice

/-! The two adjacent truncated boxes differ by one face and one simplex increment. -/
namespace Optimum.CornerSolver

private def sixLoss (t : ℤ) : ℤ := t.toNat*((t.toNat:ℤ)+1)*((t.toNat:ℤ)+2)

private theorem loss_step (t : ℤ) :
    sixLoss (t+3) - sixLoss t = if -2 ≤ t then 3*loss2 t else 0 := by
  unfold sixLoss loss2
  split
  · by_cases h : 0 ≤ t
    · rw [Int.toNat_of_nonneg h,Int.toNat_of_nonneg (by omega)]
      ring
    · rcases (show t = -2 ∨ t = -1 by omega) with he | he <;> rw [he] <;> decide
  · rw [show (t+3).toNat = 0 by omega, show t.toNat = 0 by omega]
    norm_num

private theorem count_scaled (a b c d : ℕ) (t : ℤ)
    (ht : t = (a:ℤ)+b+c-d) (ha : a+b+c ≤ d+a+1) (hb : a+b+c ≤ d+b+1)
    (hc : a+b+c ≤ d+c+1) :
    6*(ways a b c d:ℤ) + sixLoss t = 6*((a:ℤ)+1)*(b+1)*(c+1) := by
  unfold sixLoss
  rw [show t.toNat = a+b+c-d by omega]
  exact_mod_cast small_cut a b c d ha hb hc

theorem thirds (s : ℕ) : s/3 + (s+1)/3 + (s+2)/3 = s := by
  omega

theorem early_difference {n s : ℕ} (h : ¬ late n s) :
    2*((value n (s+1):ℤ) - (value n s:ℤ)) =
      2*gain s - (if -2 ≤ cut n s then loss2 (cut n s) else 0) := by
  unfold late at h
  have hs := thirds s
  have h₀ := count_scaled (s/3) ((s+1)/3) ((s+2)/3) (n-2*s) (cut n s)
    (by unfold cut; omega) (by omega) (by omega) (by omega)
  have h₁ := count_scaled (s/3+1) ((s+1)/3) ((s+2)/3) (n-2*(s+1)) (cut n s+3)
    (by unfold cut; omega) (by omega) (by omega) (by omega)
  unfold value
  rw [balanced_next, balanced]
  have hstep := loss_step (cut n s)
  unfold gain
  rw [Nat.cast_add,Nat.cast_one] at h₁
  split_ifs at hstep ⊢ <;> linarith only [hstep,h₀,h₁]

theorem drop {n s : ℕ} (hs : stop n s) (hf : 2*(s+1) ≤ n) :
    value n (s+1) ≤ value n s := by
  by_cases h : late n s
  · exact late_drop h hf
  obtain ⟨ht,hg⟩ := hs.resolve_left h
  have he := early_difference h
  rw [if_pos ht] at he
  omega

theorem rise {n s : ℕ} (hs : ¬ stop n s) :
    value n s < value n (s+1) := by
  have he := early_difference (show ¬ late n s from fun h => hs (.inl h))
  have hpos : 0 < gain s := by unfold gain; positivity
  unfold stop at hs
  split_ifs at he <;> omega

/-- An exact maximizing width sum for every nonnegative budget. -/
theorem choice_optimal (n s : ℕ) (hs : s ≤ n/2) : value n s ≤ value n (choice n) := by
  obtain ⟨hfeas,hend,hfirst⟩ := choice_spec n
  rcases le_total s (choice n) with h | h
  · have ht : ∀ t : ℕ, s ≤ t → t ≤ choice n → value n s ≤ value n t := by
      intro t hst
      induction t, hst using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ t _ ih =>
        intro hlt
        have hbefore : ¬ stop n t := fun hstop => (not_le_of_gt hlt) (hfirst _ hstop)
        exact (ih ((Nat.le_succ t).trans hlt)).trans (rise hbefore).le
    exact ht _ h le_rfl
  · induction s, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t hct ih =>
      have hstop : stop n (choice n) := hend.resolve_left (by omega)
      exact (drop (stop_monotone hstop hct) (by omega)).trans (ih (by omega))

end Optimum.CornerSolver
