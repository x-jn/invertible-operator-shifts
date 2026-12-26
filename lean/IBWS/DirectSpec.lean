module

public import IBWS.PostEV
public import IBWS.DProfile
public import IBWS.Common
public import IBWS.Cut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Two truncations for the interpolated example

The first truncation improves the positive coefficients of F. The second
uses this improvement to estimate the entire product. Both use truncations
of the same Laurent series of the second factor. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

def slope (t : ℝ) := -log (1-t)
def gap (t : ℝ) := exp (-4/t)
def thin (t : ℝ) := exp (-8/t)
def short (t : ℝ) := ⌊exp (1/(64*t))⌋₊
def cost (t : ℝ) := exp (1/(1024*t))
def margin (t : ℝ) := exp (1/(256*t))

def la (b : ℤ → ℂ) (L : ℕ) (z : ℂ) := series (cut b L) z / z^L

def Belt (t : ℝ) (z : ℂ) : Prop := 1-4*t ≤ ‖z‖ ∧ ‖z‖ ≤ 1-t/8

def Narrow (t : ℝ) (z : ℂ) : Prop :=
  0 < ‖z‖ ∧ |log ‖z‖ + slope t| ≤ gap t

def Low (f : ℂ → ℂ) (t B : ℝ) (ζ : ℂ) : Prop :=
  ∃ q : ℂ, ‖q - rad t ζ‖ ≤ t/8 ∧ exp (-B) ≤ ‖f q‖

structure Peak (t : ℝ) (K : ℕ) : Prop where
  large : short t ≤ K
  small : (K : ℝ) ≤ exp (1/t)
  left : ∀ {i j : ℕ}, i ≤ j → j ≤ K →
    d i - slope t * i ≤ d j - slope t * j
  right : ∀ {i j : ℕ}, K ≤ i → i ≤ j →
    d j - slope t * j ≤ d i - slope t * i

structure Factor (a : ℕ → ℝ) (b : ℤ → ℂ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  nz : ∃ j : ℤ, b j ≠ 0
  front : Major a (cut b 0) C
  back : ∀ m : ℕ, ‖b (-(m:ℤ))‖ ≤ exp (C - d m)

def pot (a : ℕ → ℝ) (i : ℤ) := a (-i).toNat - d i.toNat
def alt (a : ℕ → ℝ) (p : ℝ) (i : ℤ) := (p+1)*a (-i).toNat - d i.toNat / 2048
def wt (u : ℤ → ℝ) (i : ℤ) := exp (u i)

def WeightedBound (u v : ℤ → ℝ) (F b : ℤ → ℂ) (C : ℝ) : Prop :=
  ∀ p : ℤ, Summable (fun i => ‖F i‖ * wt u i * (‖b (p-i)‖ / wt v (i-p))) ∧
    (∑' i, ‖F i‖ * wt u i * (‖b (p-i)‖ / wt v (i-p))) ≤ C

def Vanish (F b : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, HasSum (fun i : ℤ => F i * b (k-i)) 0

def Improved (F : ℤ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖F n‖ ≤ exp (C + d n / 4096)

def Piece (u v : ℤ → ℝ) (N L : ℕ) (z : ℂ) (E η : ℝ) : Prop :=
  ∀ j : ℤ, -(L:ℤ) ≤ j →
    (∀ i : ℤ, -(N:ℤ) ≤ i → i ≤ j - N + L →
      v (i - (j-N)) - u i + log ‖z‖ * j ≤ E - η * |(j:ℝ)|) ∨
    (∀ i : ℤ, i < -(N:ℤ) ∨ j - N + L < i →
      v (i - (j-N)) - u i + log ‖z‖ * j ≤ E - η * |(j:ℝ)|)

def First (a : ℕ → ℝ) (F b : ℤ → ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ K : ℕ, Peak t K →
    ∀ z : ℂ, Narrow t z →
    ‖la b K z * series (cut F 0) z‖ ≤ exp (D * scale a t)

def Second (a : ℕ → ℝ) (F b : ℤ → ℂ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ D : ℝ, ∀ᶠ N : ℕ in atTop, let t := a N / N
    ∀ z : ℂ, Belt t z →
      ‖la b (short t) z * series (cut F N) z‖ ≤ exp (D - p*a N + 1000*scale a t)

def Lower (a : ℕ → ℝ) (b : ℤ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, Good (la b (short t)) t (A * scale a t)

def Upper (a : ℕ → ℝ) (b : ℤ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, Belt t z →
    ‖la b (short t) z‖ ≤ exp (A * scale a t)

def Closeness (b : ℤ → ℂ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0,
    (∀ z : ℂ, Belt t z → ‖la b (short t) z - la b (short (2*t)) z‖ ≤ exp (-margin t)) ∧
    (∀ K : ℕ, Peak t K → ∀ z : ℂ, Narrow t z →
      ‖la b K z - la b (short t) z‖ ≤ exp (-margin t))

def PolynomialGrowth (F : ℤ → ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z‖ = 1-t →
    ‖series (cut F 0) z‖ ≤ exp (D * (1/t)^110)

end IBWS.Interp.Direct
