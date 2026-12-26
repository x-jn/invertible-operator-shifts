module

public import IBWS.Interpolated
public import IBWS.StrongSpec

@[expose] public section

/-! # The interpolation example and the precise scope of its external input -/

noncomputable section
open MeasureTheory Filter IBWS
open scoped Topology
namespace IBWSRegistry

/- The part of Esterle–Volberg, Theorem 5.8, needed for the interpolation example.
The scalar weighted space is identified with ordinary ℓ² by multiplying each coordinate
by its weight. For the indicated class of weights, every nonzero proper closed subspace
invariant under both shifts contains a nonzero vector supported on the nonnegative integers.
Both numerical exponents are specialized to 2 and the limiting upper ratio to zero.
This is an explicit hypothesis in the final implication below. -/

/-- Section 5. Uniform coordinates on the product of circles determine the heights
of the dyadic nodes. The linear interpolant is constant below its first node.
The resulting positive weights converge in norm to the identity at both ends.
The spectrum, both strong stability conclusions and the asymptotic constant for
inverse powers are unconditional. Only transitivity uses the analytic-vector principle. -/
theorem interpolation :
    let analyticVectorPrinciple : Prop :=
      ∀ (w : ℤ → ℝ) (S R : Op (Seq ℂ)),
        let m (n : ℕ) := Real.log (w (-(n : ℤ)))
        let q (n k : ℕ) := w k / w ((n : ℤ) + k)
        (∀ i, 0 < w i) →
        ((∀ (x : Seq ℂ) (i : ℤ), S x (i+1) = ((w (i+1) / w i : ℝ) : ℂ) * x i) ∧
         (∀ (x : Seq ℂ) (i : ℤ), R x i = ((w i / w (i+1) : ℝ) : ℂ) * x (i+1)) ∧
         R ∘L S = 1 ∧ S ∘L R = 1) →
        spectrum ℂ S = {z : ℂ | ‖z‖ = 1} →
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, m n / n^2) atTop atTop →
        (∀ᶠ n : ℕ in atTop, m n / n * (Real.log n)^2 ≤
          m (n+1) / (n+1) * (Real.log (n+1))^2) →
        (∀ᶠ n : ℕ in atTop, (m n - 2 * Real.log n) + (m (n+2) - 2 * Real.log (n+2)) ≤
          2 * (m (n+1) - 2 * Real.log (n+1))) →
        ((∀ n, BddAbove (Set.range (q n))) ∧
          Tendsto (fun n => Real.log (sSup (Set.range (q n))) / m n) atTop (𝓝 0)) →
        ∀ M : Submodule ℂ (Seq ℂ), IsClosed (M : Set (Seq ℂ)) → M ≠ ⊥ → M ≠ ⊤ →
        (∀ x ∈ M, S x ∈ M) → (∀ x ∈ M, R x ∈ M) →
        ∃ x ∈ M, x ≠ 0 ∧ ∀ i : ℤ, i < 0 → (x : Seq ℂ) i = 0
    let Y := ℕ → UnitAddCircle
    let digit (y : Y) (j : ℕ) := 2 * (AddCircle.equivIco (1 : ℝ) 0 (y j)).val - 1
    let node (y : Y) (j : ℕ) := (1/1000) * (Real.sqrt 2)^j * digit y j
    let g (y : Y) (t : ℝ) :=
      let u := max 1 t
      let j := Nat.log 2 ⌊u⌋₊
      node y j + ((u - 2^j) / 2^j) * (node y (j+1) - node y j)
    let a (y : Y) (n : ℕ) :=
      if n = 0 then 0 else Real.exp (0.97 * Real.log n + g y (Real.log n))
    let d (n : ℕ) := (n : ℝ) / Real.log (n+2)
    let w (y : Y) (i : ℤ) := Real.exp (a y (-i).toNat - d i.toNat)
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ μ.IsAddHaarMeasure ∧
      let H := Lp ℂ 2 μ
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (A : ℤ → Op H) (T R : Op (Seq H)),
        (∀ i (v : H), ∀ᵐ y ∂μ, (A i v) y = ((w y (i+1) / w y i : ℝ) : ℂ) * v y) ∧
        (∀ i j, A i ∘L A j = A j ∘L A i) ∧
        (∀ i, (A i).IsPositive ∧ (Real.exp (-2) : ℂ) • (1 : Op H) ≤ A i ∧ A i ≤ 1) ∧
        Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) ∧
        (∀ (f : Seq H) (i : ℤ), T f (i+1) = A i (f i)) ∧
        R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ 1 ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} ∧
        StronglyStable T ∧ StronglyStable (ContinuousLinearMap.adjoint T) ∧
        Tendsto (fun n : ℕ => Real.log ‖R ^ n‖ / d n) atTop (𝓝 1) ∧
        (analyticVectorPrinciple → TrivialHyperlat T) := by
  exact ⟨Interp.ν, inferInstance, inferInstance, Interp.interpolated⟩

end IBWSRegistry
