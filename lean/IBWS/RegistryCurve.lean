module

public import IBWS.Interpolated
public import IBWS.StrongSpec

@[expose] public section

/-! # Bilateral uniqueness and the interpolation example -/

noncomputable section
open MeasureTheory Filter IBWS
open scoped Topology
namespace IBWSRegistry

/-- Separation of two profiles implies uniqueness for bilateral convolution.
Both factors may have infinitely many nonzero coefficients of either sign. -/
theorem bilateral_uniqueness (x a : ℕ → ℝ) (F b : ℤ → ℂ)
    (hx0 : x 0 = 0) (hx1 : 1/2 ≤ x 1)
    (hxlo : ∀ {n m : ℕ}, 0 < n → n ≤ m → x n * ((m:ℝ)/n)^(0.95:ℝ) ≤ x m)
    (hxhi : ∀ {n m : ℕ}, 0 < n → n ≤ m → x m ≤ x n * ((m:ℝ)/n)^(0.99:ℝ))
    (ha0 : a 0 = 0) (ha1 : 1/2 ≤ a 1)
    (halo : ∀ {n m : ℕ}, 0 < n → n ≤ m → a n * ((m:ℝ)/n)^(0.95:ℝ) ≤ a m)
    (hahi : ∀ {n m : ℕ}, 0 < n → n ≤ m → a m ≤ a n * ((m:ℝ)/n)^(0.99:ℝ))
    (hg : ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, p*a n ≤ x n)
    (hz : ∀ k : ℤ, HasSum (fun i : ℤ => F i * b (k-i)) 0) :
    let d (n : ℕ) := (n : ℝ) / Real.log (n+2)
    let w (r : ℕ → ℝ) (i : ℤ) := Real.exp (r (-i).toNat - d i.toNat)
    Summable (fun i : ℤ => (‖F i‖ * w x i)^2) →
    Summable (fun i : ℤ => (‖b i‖ / w a (-i))^2) →
    (∀ i, F i = 0) ∨ (∀ i, b i = 0) := by
  intro _ _ hf hb
  exact Interp.Direct.separated ⟨hx0,hx1,hxlo,hxhi⟩ ⟨ha0,ha1,halo,hahi⟩ hg hf hb hz

/-- Section 5. The interpolation, inverse, stability, spectrum, growth and
transitivity all hold for the same shift, with no external hypothesis. -/
theorem interpolation :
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
        TrivialHyperlat T := by
  exact ⟨Interp.ν, inferInstance, inferInstance, Interp.interpolated⟩

end IBWSRegistry
