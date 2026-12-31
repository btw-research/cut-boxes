import Mathlib.Tactic

/-! Exact integer optimization for a three-dimensional box with a sum cap. -/
namespace Optimum.CornerSolver
open Finset

def box (a b c d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (a+1)) ×ˢ (range (b+1)) ×ˢ (range (c+1))).filter
    fun p => p.1 + p.2.1 + p.2.2 ≤ d

@[simp] theorem mem_box {a b c d : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ box a b c d ↔ p.1 ≤ a ∧ p.2.1 ≤ b ∧ p.2.2 ≤ c ∧ p.1 + p.2.1 + p.2.2 ≤ d := by
  simp [box,Nat.lt_succ_iff,and_assoc]

def ways (a b c d : ℕ) : ℕ := (box a b c d).card

def balanced (s d : ℕ) : ℕ := ways (s/3) ((s+1)/3) ((s+2)/3) d

def value (n s : ℕ) : ℕ := balanced s (n-2*s)

def late (n s : ℕ) : Prop := n-2*s ≤ 2*(s/3)+2

def cut (n s : ℕ) : ℤ := 3*(s:ℤ)-n

/-- Increment of the full box when the smallest width increases. -/
def gain (s : ℕ) : ℤ := (↑((s+1)/3 : ℕ)+1) * (↑((s+2)/3 : ℕ)+1)

/-- Twice the increase in the removed corner when t ≥ -2. -/
def loss2 (t : ℤ) : ℤ := 3*t^2 + 15*t + 20

def stop (n s : ℕ) : Prop :=
  late n s ∨ (-2 ≤ cut n s ∧ 2*gain s ≤ loss2 (cut n s))

instance (n s : ℕ) : Decidable (stop n s) := by unfold stop late; infer_instance

end Optimum.CornerSolver
