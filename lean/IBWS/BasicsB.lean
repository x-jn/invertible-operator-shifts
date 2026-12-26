module

public import IBWS.Alphabet
public import IBWS.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # The second system of weights

An edge indexed by the radius s runs between radii s and s+1.
The sign of the drift reverses on the two half-lines. -/
noncomputable section
open Finset Filter
namespace IBWS

def edgeB : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 ^ (2 ^ (j+1) : ℕ)

theorem edgeB_strict : StrictMono edgeB := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => simp [edgeB]
  | succ j =>
    simp only [edgeB]
    exact pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
      (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _))

def cB (ε : ℝ) (j : ℕ) : ℝ := min ε (10000 / Real.log (edgeB (j+1) : ℝ))

def costB (ε : ℝ) (s : ℕ) : ℝ := cB ε (block edgeB_strict s)

def radiusB (i : ℤ) : ℕ := if 0 ≤ i then i.natAbs else (i+1).natAbs

def radialB (ε : ℝ) (x : X) (d : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ range n, costB ε s * ((sigma (block edgeB_strict s) x : ℝ) + d)

def logB (ε : ℝ) (x : X) (i : ℤ) : ℝ :=
  radialB ε x (if 0 ≤ i then -1 else 1) i.natAbs

def wB (ε : ℝ) (x : X) (i : ℤ) : ℝ := Real.exp (logB ε x i)
def aB (ε : ℝ) (i : ℤ) (x : X) : ℝ := wB ε x (i+1) / wB ε x i

def center (h : ℤ → ℝ) (c : ℝ) (i : ℤ) : ℝ := h i + c * i
def tilt (F : ℤ → ℂ) (c : ℝ) (i : ℤ) : ℂ := F i * (Real.exp (-c * i) : ℂ)

/-- Estimates at one crossing. The inputs are already centred. -/
structure BCut (h g : ℤ → ℝ) (L M : ℕ) (c : ℝ) : Prop where
  xin : ∀ i : ℤ, |i| ≤ (M:ℤ) → c * |(i:ℝ)| - 4 * L ≤ h i
  yin : ∀ i : ℤ, |i| ≤ (M:ℤ) → g i ≤ 4 * L - c * |(i:ℝ)|
  gap : ∀ i : ℤ, (M:ℤ) ≤ |i| → 2 * c * M - 8 * L ≤ h i - g i
  xlip : ∀ i t : ℤ, h i - h t ≤ c * |((i-t:ℤ):ℝ)| + 6 * L
  ylip : ∀ i t : ℤ, g i - g t ≤ c * |((i-t:ℤ):ℝ)| + 6 * L

def CrossingB (ε : ℝ) (h g : ℤ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ j ≥ N, BCut (center h (cB ε j)) (center g (cB ε j))
    (edgeB j) (edgeB (j+1)) (cB ε j)

/-- Exponents in the analytic estimates. D absorbs the fixed coefficients. -/
def upperB (C : ℝ) (L M : ℕ) : ℝ :=
  Real.log (2 * (M:ℝ) + 1) + Real.log C + 4 * L

def prodB (C : ℝ) (L M : ℕ) (c : ℝ) : ℝ :=
  Real.log (4 * (M:ℝ) + 1) + Real.log C + 16 * L - (3/4) * c * M

end IBWS
