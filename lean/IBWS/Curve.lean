module

public import IBWS.AnalyticSpec
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Scalar weights defined by interpolation at dyadic nodes -/

noncomputable section
open Real Filter
open scoped Topology
namespace IBWS.Interp

def Bounded (x : ℕ → ℝ) : Prop := ∀ j, |x j| ≤ 1

def delta (j : ℕ) : ℝ := 1 / ((j:ℝ)+2)^2

def Rises (x y : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ j ≥ m, x j = y j + 2*delta j

def level (t : ℝ) : ℕ := Nat.log 2 ⌊max 1 t⌋₊

def node (x : ℕ → ℝ) (j : ℕ) : ℝ := (1/1000) * (Real.sqrt 2)^j * x j

def line (x : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  node x j + ((t - 2^j) / 2^j) * (node x (j+1) - node x j)

def curve (x : ℕ → ℝ) (t : ℝ) : ℝ := line x (level t) (max 1 t)

def amp (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else exp (0.97 * log n + curve x (log n))

def rho (a b : ℕ → ℝ) (i : ℤ) : ℝ := exp (a (-i).toNat - b i.toNat)

def v (a : ℕ → ℝ) : ℤ → ℝ := rho d a

structure Profile (b : ℕ → ℝ) : Prop where
  zero : b 0 = 0
  mono : Monotone b
  add : ∀ n m : ℕ, b (n + m) ≤ b n + b m
  first : b 1 ≤ 2
  grows : Tendsto b atTop atTop
  sublinear : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 0)
  slope : ∀ n : ℕ, 0 < n → b (n+1) - b n ≤ b n / n

end IBWS.Interp
