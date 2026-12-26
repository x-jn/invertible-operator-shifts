module

public import IBWS.Spec
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Specification of the near-unitary example -/
open Filter
open scoped Topology
namespace IBWS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def StronglyStable (T : E →L[ℂ] E) : Prop :=
  ∀ v : E, Tendsto (fun n : ℕ => (T ^ n) v) atTop (𝓝 0)

/-- Two-sided comparison of the logarithm of the norm of the powers of R. -/
def LogGrowth (R : E →L[ℂ] E) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n : ℕ in atTop,
    l * n / Real.log (n + 2) ≤ Real.log ‖R ^ n‖ ∧
    Real.log ‖R ^ n‖ ≤ u * n / Real.log (n + 2)

/-- All clauses refer to the same sequence of weights and the same shift.
Convergence along the cofinite filter on the integers covers both ends. -/
def NearIdExample (ε : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∃ (A : ℤ → H →L[ℂ] H) (T R U : Seq H →L[ℂ] Seq H),
    (∀ m n : ℤ, A m ∘L A n = A n ∘L A m) ∧
    (∀ i : ℤ, (A i).IsPositive ∧
      (Real.exp (-2 * ε) : ℂ) • (1 : H →L[ℂ] H) ≤ A i ∧ A i ≤ 1) ∧
    Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) ∧
    (∀ (x : Seq H) (i : ℤ), T x (i+1) = A i (x i)) ∧
    R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ 1 ∧
    (∀ (x : Seq H) (i : ℤ), U x (i+1) = x i) ∧
    ‖T - U‖ ≤ 1 - Real.exp (-2 * ε) ∧
    TrivialHyperlat T ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} ∧
    StronglyStable T ∧ StronglyStable (ContinuousLinearMap.adjoint T) ∧ LogGrowth R

def TheoremB : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℂ H)
      (_c : CompleteSpace H), TopologicalSpace.SeparableSpace H ∧
      ¬ FiniteDimensional ℂ H ∧ NearIdExample ε H

end IBWS
