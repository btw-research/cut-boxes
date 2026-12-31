import Optimum.SolverDefs

/-!
# Exact counts in a box with a sum cap

Pascal's identity telescopes in each of the three coordinates. This gives
inclusion-exclusion for every cap. For a shallow cut, reflection sends the
discarded points to a single simplex.
-/

namespace Optimum.CornerSolver
open Finset

/-- Number of nonnegative integer triples with sum strictly less than `t`. -/
def simplex (t : ℕ) : ℕ := t * (t+1) * (t+2) / 6

private theorem simplex_prod (t : ℕ) : 6 * (t+2).choose 3 = t * (t+1) * (t+2) := by
  rw [show 6 = Nat.factorial 3 from rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ, Nat.descFactorial]
  ring

private theorem simplex_eq_choose (t : ℕ) : simplex t = (t+2).choose 3 := by
  rw [simplex, ← simplex_prod, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

theorem six_simplex (t : ℕ) : 6 * simplex t = t * (t+1) * (t+2) := by
  rw [simplex_eq_choose, simplex_prod]

/-- Strict cap in dimension `r`, with zero also covering an exhausted cap. -/
private def layer (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | t+1 => (t+r).choose r

private theorem layer_step (r t : ℕ) :
    layer r t = layer (r+1) t - layer (r+1) (t-1) := by
  cases t with
  | zero => simp [layer]
  | succ t =>
    cases t with
    | zero => simp [layer]
    | succ n =>
      simp only [layer, Nat.succ_sub_one, Nat.succ_add, Nat.add_succ, Nat.choose_succ_succ, Nat.cast_add]
      ring

private theorem layer_sum (r t m : ℕ) :
    ∑ i ∈ range m, layer r (t-i) = layer (r+1) t - layer (r+1) (t-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, layer_step r (t-m), Nat.sub_add_eq]
    ring

private theorem layer_zero (d i j k : ℕ) :
    (if i+j+k ≤ d then (1 : ℤ) else 0) = layer 0 (d+1-i-j-k) := by
  cases ht : d+1-i-j-k with
  | zero => rw [if_neg (by omega), layer]
  | succ n => rw [if_pos (by omega), layer, Nat.choose_zero_right, Nat.cast_one]

private theorem layer_three (t : ℕ) : layer 3 t = (simplex t : ℤ) := by
  rw [simplex_eq_choose]
  cases t with
  | zero => rfl
  | succ t => rw [layer, show t + 3 = t.succ + 2 by omega]

private theorem sum_two (t b c : ℕ) :
    (∑ j ∈ range b, ∑ k ∈ range c, layer 0 (t-j-k)) =
      layer 2 t - layer 2 (t-b) - (layer 2 (t-c) - layer 2 (t-c-b)) := by
  simp_rw [layer_sum, sum_sub_distrib, Nat.sub_right_comm t _ c, layer_sum]

private theorem sum_three (t a b c : ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b, ∑ k ∈ range c, layer 0 (t-i-j-k)) =
      layer 3 t - layer 3 (t-a) - layer 3 (t-b) - layer 3 (t-c)
      + layer 3 (t-b-a) + layer 3 (t-c-b) + layer 3 (t-c-a) - layer 3 (t-c-b-a) := by
  simp_rw [sum_two, sum_sub_distrib, Nat.sub_right_comm t _ b,
    Nat.sub_right_comm t _ c, Nat.sub_right_comm (t-c) _ b, layer_sum]
  ring

/-- Inclusion-exclusion for a box with arbitrary nonnegative sum cap.
Successive natural subtractions encode the empty simplices. -/
theorem ways_eq (a b c d : ℕ) :
    (ways a b c d : ℤ) = (simplex (d+1) : ℤ) - simplex (d-a) - simplex (d-b) - simplex (d-c)
      + simplex (d-a-b-1) + simplex (d-b-c-1) + simplex (d-c-a-1) - simplex (d-a-b-c-2) := by
  rw [ways, box, ← sum_boole, sum_product]
  simp_rw [sum_product, layer_zero, sum_three, layer_three]
  rw [Nat.add_sub_add_right, Nat.add_sub_add_right, Nat.add_sub_add_right,
    show d-b-(a+1) = d-a-b-1 by omega, show d-c-(b+1) = d-b-c-1 by omega,
    show d-c-(a+1) = d-c-a-1 by omega, show d-b-c-1-(a+1) = d-a-b-c-2 by omega]

/-- If no coordinate bound cuts through the simplex, the cap alone counts. -/
private theorem ways_low (a b c d : ℕ) (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c) :
    ways a b c d = simplex (d+1) := by
  have h := ways_eq a b c d
  simpa [Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb, Nat.sub_eq_zero_of_le hc,
    show simplex 0 = 0 from rfl] using h

private theorem ways_full (a b c d : ℕ) (h : a+b+c ≤ d) :
    ways a b c d = (a+1)*(b+1)*(c+1) := by
  rw [ways, box, filter_true_of_mem]
  · simp [mul_assoc]
  · rintro ⟨x,y,z⟩ hx
    simp at hx ⊢
    omega

/-- The complement in the box reflects to the same box at the opposite cap. -/
theorem ways_reflect (a b c d : ℕ) (h : d < a+b+c) :
    ways a b c d + ways a b c (a+b+c-d-1) = (a+1)*(b+1)*(c+1) := by
  let S := range (a+1) ×ˢ range (b+1) ×ˢ range (c+1)
  have hsub : box a b c d ⊆ S := filter_subset _ _
  have he : (S \ box a b c d).card = (box a b c (a+b+c-d-1)).card := by
    apply card_bij' (fun p _ => (a-p.1,b-p.2.1,c-p.2.2))
      (fun p _ => (a-p.1,b-p.2.1,c-p.2.2))
    · rintro ⟨x,y,z⟩ hx
      simp only [S, mem_sdiff, mem_box, mem_product, mem_range] at hx ⊢
      omega
    · rintro ⟨x,y,z⟩ hx
      simp only [S, mem_sdiff, mem_box, mem_product, mem_range] at hx ⊢
      omega
    · rintro ⟨x,y,z⟩ hx
      simp only [S, mem_sdiff, mem_box, mem_product, mem_range, Prod.mk.injEq] at hx ⊢
      omega
    · rintro ⟨x,y,z⟩ hx
      simp only [mem_box, Prod.mk.injEq] at hx ⊢
      omega
  rw [ways, ways, ← he, add_comm, card_sdiff_add_card_eq_card hsub]
  simp [S, mul_assoc]

/-- A cut of depth at most each coordinate size removes exactly one simplex. -/
theorem small_cut (a b c d : ℕ) (ha : a+b+c ≤ d+a+1) (hb : a+b+c ≤ d+b+1)
    (hc : a+b+c ≤ d+c+1) :
    6*ways a b c d + (a+b+c-d)*(a+b+c-d+1)*(a+b+c-d+2) = 6*(a+1)*(b+1)*(c+1) := by
  by_cases h : d < a+b+c
  · have he := ways_reflect a b c d h
    rw [ways_low a b c (a+b+c-d-1) (by omega) (by omega) (by omega),
      show a+b+c-d-1+1 = a+b+c-d by omega] at he
    rw [← six_simplex, ← Nat.left_distrib, he]
    ring
  · rw [ways_full a b c d (by omega), Nat.sub_eq_zero_of_le (by omega)]
    ring

end Optimum.CornerSolver
