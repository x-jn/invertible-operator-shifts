module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # The analytic implication after the annihilator has been obtained

No assertion from Esterle–Volberg is assumed by the truncation theorem.
The hypotheses precisely specify the scalar data presented to it. -/

noncomputable section
open Filter Real
open scoped Topology

namespace IBWS.Interp

/-- Relative growth between any two positive integer arguments. -/
structure Regular (a : ℕ → ℝ) : Prop where
  zero : a 0 = 0
  one : 1/2 ≤ a 1
  lower : ∀ {n m : ℕ}, 0 < n → n ≤ m →
    a n * ((m : ℝ) / n) ^ (0.95 : ℝ) ≤ a m
  upper : ∀ {n m : ℕ}, 0 < n → n ≤ m →
    a m ≤ a n * ((m : ℝ) / n) ^ (0.99 : ℝ)

def d (n : ℕ) : ℝ := (n : ℝ) / log (n + 2)

def Slow (b : ℕ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ j : ℕ, ‖b j‖ ≤ exp (C + t*j)

def Major (a : ℕ → ℝ) (b : ℕ → ℂ) (C : ℝ) : Prop :=
  ∀ j : ℕ, ‖b j‖ ≤ exp (C + a j)

def Rapid (a : ℕ → ℝ) (F : ℤ → ℂ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ n : ℕ, ‖F (-(n:ℤ))‖ ≤ exp (C - p*a n)

def Front (F : ℤ → ℂ) : Prop := ∃ C : ℝ, ∀ n : ℕ, ‖F n‖ ≤ exp (C + d n)

def Annihilates (h : ℕ → ℂ) (F : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, HasSum (fun j : ℕ => h j * F (k - j)) 0

def PostEV : Prop :=
  ∀ (a : ℕ → ℝ) (F : ℤ → ℂ) (h : ℕ → ℂ),
    Regular a → Front F → Rapid a F → (∃ j, h j ≠ 0) →
    (∃ C, Major a h C) → Annihilates h F → ∀ k, F k = 0

def series (b : ℕ → ℂ) (z : ℂ) : ℂ := ∑' j, b j * z^j

def cut (F : ℤ → ℂ) (N j : ℕ) : ℂ := F ((j : ℤ) - N)

def cauchy (b c : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (j+1), b i * c (j-i)

def scale (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun j : ℕ => a j - t/32 * j)

def rad (t : ℝ) (ζ : ℂ) : ℂ := ((1-t : ℝ) : ℂ) * ζ

def Good (f : ℂ → ℂ) (t B : ℝ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → ∃ q : ℂ, ‖q - rad t ζ‖ ≤ t/8 ∧ exp (-B) ≤ ‖f q‖

end IBWS.Interp
