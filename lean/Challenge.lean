module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Invertible bilateral operator-weighted shifts with transitive commutant

All spaces and all linear maps are complex. Right shifts are indexed by
their input coordinate. The Hamid–Pearcy matrix is stated in its original
left-shift convention. All assertions are unconditional except the last
implication in the supplementary interpolation example. Its literature
input is written out as a proposition below.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace IBWS

/-- The Hilbert direct sum of copies of H over the integers. -/
abbrev Seq (H : Type) [NormedAddCommGroup H] := lp (fun _ : ℤ => H) 2

/-- Bounded complex-linear endomorphisms. -/
abbrev Op (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

/-- Every closed complex subspace invariant under the full commutant is trivial. -/
def TrivialHyperlat {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : Prop :=
  ∀ M : Submodule ℂ V, IsClosed (M : Set V) →
    (∀ B : V →L[ℂ] V, B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M) →
    M = ⊥ ∨ M = ⊤

/-- Strong convergence of the positive powers to zero. -/
def StronglyStable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) : Prop :=
  ∀ v : E, Tendsto (fun n : ℕ => (T ^ n) v) atTop (𝓝 0)

end IBWS

namespace IBWSRegistry
open IBWS

/-- Theorem A and §7. The same shift has the two stated norms, dense commutant
orbits and both compactness exclusions. Here W and V are the cumulative
products and their inverses, respectively. -/
theorem two_point :
    ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℂ H) (_c : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (P A B W V : ℤ → Op H) (T R : Op (Seq H)),
        (∀ i, P i ≠ 0 ∧ P i ≠ 1 ∧ P i ∘L P i = P i ∧
          ∀ v w : H, inner ℂ (P i v) w = inner ℂ v (P i w)) ∧
        (∀ i j, P i ∘L P j = P j ∘L P i) ∧
        (∀ i v, A i v = P i v + (65536 : ℂ)⁻¹ • (v - P i v)) ∧
        (∀ i v, B i v = P i v + (65536 : ℂ) • (v - P i v)) ∧
        (∀ i j, A i ∘L A j = A j ∘L A i) ∧
        (∀ i, (A i).IsPositive ∧ (65536 : ℂ)⁻¹ • (1 : Op H) ≤ A i ∧ A i ≤ 1) ∧
        (∀ i, B i ∘L A i = 1 ∧ A i ∘L B i = 1 ∧ ‖A i‖ = 1 ∧ ‖B i‖ = 65536) ∧
        (∀ (f : Seq H) i, T f (i+1) = A i (f i)) ∧
        (∀ (f : Seq H) i, R f i = B i (f (i+1))) ∧
        R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ = 1 ∧ ‖R‖ = 65536 ∧ TrivialHyperlat T ∧
        (∀ f : Seq H, f ≠ 0 → Dense {v | ∃ D : Op (Seq H), D ∘L T = T ∘L D ∧ D f = v}) ∧
        W 0 = 1 ∧ (∀ i, W (i+1) = A i ∘L W i) ∧
        (∀ i, W i ∘L V i = 1 ∧ V i ∘L W i = 1) ∧
        (∀ D : Op H, (∃ K : ℝ, ∀ i, ‖W i ∘L D ∘L V i‖ ≤ K) →
          IsCompactOperator D ∨ FiniteDimensional ℂ (LinearMap.range D.toLinearMap) → D = 0) ∧
        (∀ D : Op (Seq H), D ∘L T = T ∘L D →
          IsCompactOperator D ∨ FiniteDimensional ℂ (LinearMap.range D.toLinearMap) → D = 0) ∧
        ∀ v : H, v ≠ 0 → ∀ u : H,
          (¬ Tendsto (fun i => A i v) atTop (𝓝 u)) ∧
          (¬ Tendsto (fun i => A i v) atBot (𝓝 u)) := by sorry

/-- Theorem B. The weights tend to the identity at both ends, and U is the
unweighted right shift. The cost on each block gives an exact formula for
the logarithmic inverse norm at every length. -/
theorem near_identity (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℂ H) (_c : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (A B : ℤ → Op H) (T R U : Op (Seq H)),
        (∀ i j, A i ∘L A j = A j ∘L A i) ∧
        (∀ i, (A i).IsPositive ∧ (Real.exp (-2*ε) : ℂ) • (1 : Op H) ≤ A i ∧ A i ≤ 1) ∧
        (∀ i, B i ∘L A i = 1 ∧ A i ∘L B i = 1) ∧
        Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) ∧
        (∀ (f : Seq H) i, T f (i+1) = A i (f i)) ∧
        (∀ (f : Seq H) i, R f i = B i (f (i+1))) ∧
        R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ 1 ∧
        (∀ (f : Seq H) i, U f (i+1) = f i) ∧ ‖T - U‖ ≤ 1 - Real.exp (-2*ε) ∧
        TrivialHyperlat T ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} ∧
        StronglyStable T ∧ StronglyStable (ContinuousLinearMap.adjoint T) ∧
        (∀ n : ℕ, ε * n / Real.log (n+2) ≤ Real.log ‖R ^ n‖ ∧
          Real.log ‖R ^ n‖ ≤ 40002 * n / Real.log (n+2)) ∧
        ∃ (N : ℕ → ℕ) (cost : ℕ → ℝ), N 0 = 0 ∧ (∀ j, N (j+1) = 2 ^ (2 ^ (j+1) : ℕ)) ∧
          (∀ j s, N j ≤ s → s < N (j+1) → cost s = min ε (10000 / Real.log (N (j+1)))) ∧
          ∀ n : ℕ, Real.log ‖R ^ n‖ = 2 * ∑ s ∈ Finset.range n, cost s := by sorry

/-- A nonscalar strong limit along any sequence of powers tending to infinity suffices.
The root is taken after the modulus, including for noninvertible operators. -/
theorem root_criterion {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Op H) (n : ℕ → ℕ) (X : Op H)
    (hn : Tendsto n atTop atTop)
    (hl : ∀ v, Tendsto (fun j => ((CFC.abs (T ^ n j)) ^ ((n j : ℝ)⁻¹)) v) atTop (𝓝 (X v)))
    (hx : ∀ z : ℂ, X ≠ z • (1 : Op H)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ D : Op H, D ∘L T = T ∘L D → ∀ v ∈ M, D v ∈ M := by sorry

/-- A right shift with a nonscalar strong limit of its weights at either end. -/
theorem one_end {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℤ → Op H) (T : Op (Seq H)) (X : Op H) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ A i ∧ spectrum ℝ (A i) ⊆ Set.Icc a b)
    (hc : ∀ i j, Commute (A i) (A j)) (ht : ∀ (f : Seq H) i, T f (i+1) = A i (f i))
    (hl : (∀ v, Tendsto (fun i => A i v) atTop (𝓝 (X v))) ∨
          (∀ v, Tendsto (fun i => A i v) atBot (𝓝 (X v))))
    (hx : ∀ z : ℂ, X ≠ z • (1 : Op H)) :
    ∃ M : Submodule ℂ (Seq H), IsClosed (M : Set (Seq H)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ D : Op (Seq H), D ∘L T = T ∘L D → ∀ v ∈ M, D v ∈ M := by sorry

/-- The positive-end limit also identifies the strong limit on the whole Hilbert sum. -/
theorem shift_roots {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℤ → Op H) (T : Op (Seq H)) (X : Op H) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ A i ∧ spectrum ℝ (A i) ⊆ Set.Icc a b)
    (hc : ∀ i j, Commute (A i) (A j)) (ht : ∀ (f : Seq H) i, T f (i+1) = A i (f i))
    (hl : ∀ v, Tendsto (fun i => A i v) atTop (𝓝 (X v))) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) i, Y f i = X (f i)) ∧
      ∀ v, Tendsto (fun n : ℕ => ((CFC.abs (T ^ n)) ^ ((n : ℝ)⁻¹)) v) atTop (𝓝 (Y v)) := by sorry

/-- Hamid–Pearcy Problem 4.4. The diagonal acts first and the shift goes left.
All spectral and point-spectrum conditions are retained, as is unitary equivalence. -/
theorem hamid_pearcy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (_hi : ¬ FiniteDimensional ℂ H)
    (θ : ℝ) (P : ℤ → Op H) (p m : Op H) (T : Op (Seq H)) (S : Op H)
    (hθ : 0 < θ) (hlt : θ < 1) (hP : ∀ i, (P i).IsPositive)
    (hs : ∀ i, spectrum ℂ (P i) ⊆ Complex.ofReal '' Set.Icc θ 1)
    (hp : ∀ v, Tendsto (fun n : ℕ => P n v) atTop (𝓝 (p v)))
    (hm : ∀ v, Tendsto (fun n : ℕ => P (-(n:ℤ)) v) atTop (𝓝 (m v)))
    (hsp : ∀ X ∈ ({p,m} : Set (Op H)), spectrum ℂ X = Complex.ofReal '' Set.Icc θ 1)
    (heig : ∀ X ∈ ({p,m} : Set (Op H)), ∀ (z : ℂ) (v : H), v ≠ 0 → X v = z • v →
      z ∈ Complex.ofReal '' Set.Ioo θ 1)
    (hc : ∀ i j, Commute (P i) (P j))
    (ht : ∀ (f : Seq H) i, T f (i-1) = (if i < 0 then P i else if i ≤ 1 then 1 else P (i-1)) (f i))
    (e : H ≃ₗᵢ[ℂ] Seq H) (he : ∀ v, e (S v) = T (e v)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ D : Op H, D ∘L S = S ∘L D → ∀ v ∈ M, D v ∈ M := by sorry

/-- Truncation after the existence of a nonzero one-sided annihilator.
There is no hypothesis on the zeros of its power series. -/
theorem truncation (a : ℕ → ℝ) (F : ℤ → ℂ) (h : ℕ → ℂ)
    (h0 : a 0 = 0) (h1 : 1/2 ≤ a 1)
    (lo : ∀ {n m : ℕ}, 0 < n → n ≤ m → a n * ((m:ℝ)/n)^(0.95:ℝ) ≤ a m)
    (hi : ∀ {n m : ℕ}, 0 < n → n ≤ m → a m ≤ a n * ((m:ℝ)/n)^(0.99:ℝ))
    (hf : ∃ C : ℝ, ∀ n : ℕ, ‖F n‖ ≤ Real.exp (C + n / Real.log (n+2)))
    (hr : ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ n : ℕ, ‖F (-(n:ℤ))‖ ≤ Real.exp (C-p*a n))
    (hn : ∃ j, h j ≠ 0) (hh : ∃ C : ℝ, ∀ j, ‖h j‖ ≤ Real.exp (C+a j))
    (hz : ∀ k : ℤ, HasSum (fun j : ℕ => h j * F (k-j)) 0) : ∀ k, F k = 0 := by sorry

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
        (analyticVectorPrinciple → TrivialHyperlat T) := by sorry

end IBWSRegistry
