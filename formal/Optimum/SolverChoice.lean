import Optimum.SolverRoot

/-! Find the first stopping index by testing the three residues separately. -/
namespace Optimum.CornerSolver

def startLoss (n r : ℕ) : ℕ := up ((n:ℤ)-3*r-2) 9

def startLate (n r : ℕ) : ℕ := up ((n:ℤ)-2*r-2) 8

def coefB (n r : ℕ) : ℤ :=
  54*(3*(r:ℤ)-n)+135-2*(2+r)

def coefC (n r : ℕ) : ℤ :=
  let h := 3*(r:ℤ)-n
  3*h^2+15*h+20-2*2^r

def firstIn (n r : ℕ) : ℕ :=
  min (startLate n r) (firstRoot (coefB n r) (coefC n r) (startLoss n r))

def choice (n : ℕ) : ℕ :=
  min (n/2) (min (3*firstIn n 0) (min (3*firstIn n 1+1) (3*firstIn n 2+2)))

theorem gain_residue (a r : ℕ) (hr : r < 3) :
    gain (3*a+r) = (a:ℤ)^2 + (2+(r:ℤ))*a + 2^r := by
  unfold gain
  interval_cases r
  · rw [show (3*a+0+1)/3 = a by omega,show (3*a+0+2)/3 = a by omega]
    push_cast
    ring
  · rw [show (3*a+1+1)/3 = a by omega,show (3*a+1+2)/3 = a+1 by omega]
    push_cast
    ring
  · rw [show (3*a+2+1)/3 = a+1 by omega,show (3*a+2+2)/3 = a+1 by omega]
    push_cast
    ring

private theorem stop_residue (n a r : ℕ) (hr : r < 3) :
    stop n (3*a+r) ↔ startLate n r ≤ a ∨
      (startLoss n r ≤ a ∧ 0 ≤ quadratic (coefB n r) (coefC n r) a) := by
  have hid : loss2 (cut n (3*a+r)) - 2*gain (3*a+r) =
      quadratic (coefB n r) (coefC n r) a := by
    rw [gain_residue a r hr]
    unfold quadratic coefB coefC loss2 cut
    push_cast
    ring
  rw [stop,← hid,sub_nonneg,startLate,startLoss,up_le (by decide),up_le (by decide)]
  unfold late cut
  omega

theorem firstIn_spec (n r : ℕ) (hr : r < 3) :
    stop n (3*firstIn n r+r) ∧ ∀ a, stop n (3*a+r) → firstIn n r ≤ a := by
  obtain ⟨hl,hp,hmin⟩ := firstRoot_spec (coefB n r) (coefC n r) (startLoss n r)
  rw [stop_residue _ _ _ hr]
  constructor
  · unfold firstIn
    cases le_total (startLate n r) (firstRoot (coefB n r) (coefC n r) (startLoss n r)) with
    | inl h => exact .inl (min_eq_left h).ge
    | inr h => rw [min_eq_right h]; exact .inr ⟨hl,hp⟩
  · intro a ha
    rcases (stop_residue _ _ _ hr).mp ha with h | ⟨h₁,h₂⟩
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (hmin a h₁ h₂)

/-- At most three integer square roots suffice, independently of the budget. -/
theorem choice_spec (n : ℕ) :
    choice n ≤ n/2 ∧ (choice n = n/2 ∨ stop n (choice n)) ∧
      ∀ s, stop n s → choice n ≤ s := by
  refine ⟨min_le_left _ _,?_,?_⟩
  · by_cases h : choice n = n/2
    · exact .inl h
    right
    have h0 := (firstIn_spec n 0 (by decide)).1
    have h1 := (firstIn_spec n 1 (by decide)).1
    have h2 := (firstIn_spec n 2 (by decide)).1
    have : choice n = 3*firstIn n 0+0 ∨ choice n = 3*firstIn n 1+1 ∨
        choice n = 3*firstIn n 2+2 := by unfold choice at *; omega
    rcases this with he | he | he <;> rw [he] <;> assumption
  · intro s hs
    have he : 3*(s/3)+s%3 = s := Nat.div_add_mod s 3
    have hl := (firstIn_spec n (s%3) (by omega)).2 (s/3) (he.symm ▸ hs)
    unfold choice
    rcases (show s%3 = 0 ∨ s%3 = 1 ∨ s%3 = 2 by omega) with r | r | r <;>
      rw [r] at hl <;> omega

end Optimum.CornerSolver
