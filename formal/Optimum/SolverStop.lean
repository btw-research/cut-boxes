import Optimum.SolverBalance

/-! A stopping rule remains true at every later index. For a small sum
cap, the newly available face injects into the old layer of sum d−1. -/
namespace Optimum.CornerSolver
open Finset

private def foldFace (a d : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if p.1 ≤ a then p else
    let y := d-a-2-p.2.1
    let z := d-a-2-p.2.2
    (d-1-y-z,y,z)

theorem small_cap (a b c d : ℕ) (hb : a ≤ b) (hc : a ≤ c) (hd : 2 ≤ d)
    (hcap : d ≤ 2*a+2) : ways (a+1) b c (d-2) ≤ ways a b c d := by
  apply card_le_card_of_injOn (foldFace a d)
  · rintro ⟨x,y,z⟩ hp
    simp only [mem_coe,mem_box,foldFace] at hp ⊢
    split <;> simp only <;> omega
  · rintro ⟨x,y,z⟩ hp ⟨u,v,w⟩ hq heq
    simp only [mem_coe,mem_box,foldFace] at hp hq heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq ⊢ <;> omega

theorem balanced_next (s d : ℕ) :
    balanced (s+1) d = ways (s/3+1) ((s+1)/3) ((s+2)/3) d := by
  unfold balanced
  rw [rotate (s/3+1), show s+1+1=s+2 by omega, show (s+1+2)/3=s/3+1 by omega]

theorem late_drop {n s : ℕ} (hl : late n s) (hfeas : 2*(s+1) ≤ n) :
    value n (s+1) ≤ value n s := by
  unfold late at hl
  unfold value
  rw [balanced_next, show n-2*(s+1) = n-2*s-2 by omega]
  exact small_cap _ _ _ _ (by omega) (by omega) (by omega) hl

private theorem gain_bounds (s : ℕ) :
    (↑(s/3:ℕ)+1 : ℤ)^2 ≤ gain s ∧ gain (s+1) ≤ gain s + 2*↑(s/3:ℕ) + 3 := by
  let a : ℤ := ↑(s/3:ℕ)
  have hn : 0 ≤ a := Int.natCast_nonneg _
  have h₁ : a+1 ≤ (↑((s+1)/3:ℕ):ℤ)+1 := by unfold a; omega
  have h₂ : a+1 ≤ (↑((s+2)/3:ℕ):ℤ)+1 := by unfold a; omega
  have h₃ : (↑((s+1+1)/3:ℕ):ℤ)+1 ≤ a+2 := by unfold a; omega
  have h₄ : (↑((s+1+2)/3:ℕ):ℤ)+1 ≤ a+2 := by unfold a; omega
  have hl : (a+1)^2 ≤ gain s := by
    rw [sq]
    exact mul_le_mul h₁ h₂ (by omega) (by omega)
  have hu : gain (s+1) ≤ (a+2)^2 := by
    rw [sq]
    exact mul_le_mul h₃ h₄ (by omega) (by omega)
  change (a+1)^2 ≤ gain s ∧ gain (s+1) ≤ gain s + 2*a + 3
  exact ⟨hl,by nlinarith only [hl,hu]⟩

private theorem continue_loss {t a g h : ℤ} (ht : -2 ≤ t)
    (hl : (a+1)^2 ≤ g) (hu : h ≤ g+2*a+3) (he : 2*g ≤ loss2 t) :
    2*h ≤ loss2 (t+3) := by
  unfold loss2 at *
  have hbound : a+1 ≤ 2*(t+3) := by
    by_contra! hbad
    have hsq : (2*(t+3))^2 < (a+1)^2 :=
      pow_lt_pow_left₀ hbad (by omega) (by decide)
    nlinarith only [ht,hl,he,hsq,sq_nonneg (t+2)]
  nlinarith only [hbound,hu,he,ht]

theorem stop_next {n s : ℕ} (hs : stop n s) : stop n (s+1) := by
  rcases hs with h | ⟨h₁,h₂⟩
  · left
    unfold late at *
    omega
  · right
    rw [show cut n (s+1) = cut n s + 3 by unfold cut; omega]
    exact ⟨by omega, continue_loss h₁ (gain_bounds s).1 (gain_bounds s).2 h₂⟩

theorem stop_monotone {n s t : ℕ} (h : stop n s) (hst : s ≤ t) : stop n t := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact stop_next ih

end Optimum.CornerSolver
