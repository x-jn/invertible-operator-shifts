module

public import IBWS.Curve
public import IBWS.Spec
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

/-! # A precise external input for the supplementary example

We need only the existence of one nonzero analytic vector in a nontrivial
closed translation-invariant subspace. We state this as an explicit argument,
in the ordinary unweighted Hilbert sum after conjugating by the weight.
-/

noncomputable section
open Real Filter
open scoped Topology
namespace IBWS.Interp

abbrev Scalars := Seq ℂ
abbrev ScalarOp := Scalars →L[ℂ] Scalars

def Ordinary (w : ℤ → ℝ) (T R : ScalarOp) : Prop :=
  (∀ (x : Scalars) (i : ℤ), T x (i+1) = ((w (i+1) / w i : ℝ) : ℂ) * x i) ∧
  (∀ (x : Scalars) (i : ℤ), R x i = ((w i / w (i+1) : ℝ) : ℂ) * x (i+1)) ∧
  R ∘L T = 1 ∧ T ∘L R = 1

def moment (w : ℤ → ℝ) (n : ℕ) : ℝ := log (w (-(n:ℤ)))
def quotient (w : ℤ → ℝ) (n k : ℕ) : ℝ := w k / w ((n:ℤ) + k)

def Diverges (w : ℤ → ℝ) : Prop :=
  Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, moment w n / n^2) atTop atTop

def LogMonotone (w : ℤ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, moment w n / n * (log n)^2 ≤
    moment w (n+1) / (n+1) * (log (n+1))^2

def LogConcave (w : ℤ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (moment w n - 2 * log n) +
    (moment w (n+2) - 2 * log (n+2)) ≤ 2 * (moment w (n+1) - 2 * log (n+1))

def RatioZero (w : ℤ → ℝ) : Prop :=
  (∀ n, BddAbove (Set.range (quotient w n))) ∧
    Tendsto (fun n => log (sSup (Set.range (quotient w n))) / moment w n) atTop (𝓝 0)

/-- The translation-invariant consequence of Esterle–Volberg 5.8
specialized to A = α = 2 and upper ratio zero. -/
def EV58 : Prop :=
  ∀ (w : ℤ → ℝ) (T R : ScalarOp),
    (∀ i, 0 < w i) → Ordinary w T R → spectrum ℂ T = {z : ℂ | ‖z‖ = 1} →
    Diverges w → LogMonotone w → LogConcave w → RatioZero w →
    ∀ M : Submodule ℂ Scalars, IsClosed (M : Set Scalars) → M ≠ ⊥ → M ≠ ⊤ →
    (∀ x ∈ M, T x ∈ M) → (∀ x ∈ M, R x ∈ M) →
    ∃ x ∈ M, x ≠ 0 ∧ ∀ i : ℤ, i < 0 → (x : Scalars) i = 0

def Kills (w : ℤ → ℝ) (F : ℤ → ℂ) (x : Scalars) : Prop :=
  ∀ k : ℤ, HasSum (fun i : ℤ => F (k-i) * (x i / (w i : ℂ))) 0

def Testable (w : ℤ → ℝ) (F : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, Summable (fun i : ℤ => (‖F (k-i)‖ / w i)^2)

end IBWS.Interp
