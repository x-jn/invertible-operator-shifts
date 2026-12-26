module

public import IBWS.Multiplier
public import Mathlib.MeasureTheory.Group.Prod
public import IBWS.Shift

@[expose] public section

/-! # Commuting partial translations

The ratio that enters the test at coordinate `i` uses the source coordinate
`i + p`. First bound it on the chosen measurable set, then use zero outside.
There is no assumption that pointwise multiplication by the full weight
sequence defines a bounded map on the ambient Hilbert space.
-/

noncomputable section
open MeasureTheory

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {w : α → ℤ → ℝ}
  {s : ℝ} {T : V₂ μ →L[ℂ] V₂ μ} {τ : α → α} {D : Set α}

/-- A comparison constant for any prescribed displacement, uniform in the
coordinate and the point of the probability space. -/
theorem UniformWeights.translate_bound (hw : UniformWeights w) (p : ℤ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x i, w x i ≤ B * w x (i + p) := by
  obtain ⟨L, hL, step⟩ := hw.2.2
  induction p using Int.induction_on with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih =>
    obtain ⟨B, hB, hb⟩ := ih
    refine ⟨B * L, mul_pos hB hL, fun x i => ?_⟩
    rw [mul_assoc, ← add_assoc]
    exact (hb x i).trans (mul_le_mul_of_nonneg_left (step x (i+n)).2 hB.le)
  | pred n ih =>
    obtain ⟨B, hB, hb⟩ := ih
    refine ⟨B * L, mul_pos hB hL, fun x i => ?_⟩
    rw [mul_assoc]
    apply (hb x i).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    have h := (step x (i + (-(n : ℤ) - 1))).1
    rw [show i + (-(n : ℤ) - 1) + 1 = i + -(n : ℤ) by omega] at h
    exact h

private theorem test_fibres (hw : UniformWeights w) (hτ : MeasurePreserving τ μ μ)
    (hD : MeasurableSet D)
    (hK : ∃ K : ℝ, 0 < K ∧ ∀ y ∈ D, ∀ i, w y i ≤ K * w (τ y) i) (p : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℤ, ∃ A : H₂ μ →L[ℂ] H₂ μ, ‖A‖ ≤ M ∧
      ∀ v : H₂ μ, ∀ᵐ y ∂μ, (A v) y =
        D.indicator (fun z => ((w z i / w (τ z) (i+p) : ℝ) : ℂ) * v (τ z)) y := by
  obtain ⟨K, hK, hk⟩ := hK
  obtain ⟨B, hB, hb⟩ := hw.translate_bound p
  have hM := (mul_pos hK hB).le
  refine ⟨K * B, hM, fun i => ?_⟩
  let a : α → ℝ := D.indicator (fun z => w z i / w (τ z) (i+p))
  have ha : Measurable a :=
    ((hw.2.1 i).div ((hw.2.1 (i+p)).comp hτ.measurable)).indicator hD
  have hbnd : ∀ y, |a y| ≤ K * B := by
    intro y
    by_cases hy : y ∈ D
    · unfold a
      rw [Set.indicator_of_mem hy, abs_of_pos (div_pos (hw.1 _ _) (hw.1 _ _))]
      apply (div_le_iff₀ (hw.1 _ _)).mpr
      rw [mul_assoc]
      exact (hk y hy i).trans (mul_le_mul_of_nonneg_left (hb (τ y) i) hK.le)
    · simpa only [a, Set.indicator_of_notMem hy, abs_zero] using hM
  obtain ⟨A, hA, hAv⟩ := exists_mult (μ := μ) a (K * B) ha hM hbnd
  let U : H₂ μ →ₗᵢ[ℂ] H₂ μ := Lp.compMeasurePreservingₗᵢ ℂ τ hτ
  refine ⟨A ∘L U.toContinuousLinearMap, ?_, fun v => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hM (fun v => ?_)
    change ‖A (U v)‖ ≤ K * B * ‖v‖
    exact (A.le_opNorm (U v)).trans (by
      rw [U.norm_map]
      exact mul_le_mul_of_nonneg_right hA (norm_nonneg v))
  · have hU : U v =ᵐ[μ] v ∘ τ := Lp.coeFn_compMeasurePreserving v hτ
    change ∀ᵐ y ∂μ, (A (U v)) y = _
    filter_upwards [hAv (U v), hU] with y h1 h2
    rw [h1, h2]
    by_cases hy : y ∈ D <;> simp [a, hy]

private lemma cancel_test_weights {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (s : ℝ) (v : ℂ) :
    ((b / d : ℝ) : ℂ) * (((s * d / c : ℝ) : ℂ) * v) =
    ((s * b / a : ℝ) : ℂ) * (((a / c : ℝ) : ℂ) * v) := by
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have eq : b / d * (s * d / c) = s * b / a * (a / c) := by
    field_simp
  rw [eq]

/-- A bounded operator in the commutant for each translation, cut and
integer displacement. The representative formula holds on every vector. -/
theorem exists_test (hw : UniformWeights w) (hT : Realizes T w s)
    (hτ : MeasurePreserving τ μ μ) (hD : MeasurableSet D)
    (hK : ∃ K : ℝ, 0 < K ∧ ∀ y ∈ D, ∀ i, w y i ≤ K * w (τ y) i) (p : ℤ) :
    ∃ C : V₂ μ →L[ℂ] V₂ μ, C ∘L T = T ∘L C ∧
      ∀ (f : V₂ μ) (i : ℤ), ∀ᵐ y ∂μ, (C f i) y =
        D.indicator (fun z => ((w z i / w (τ z) (i+p) : ℝ) : ℂ) * (f (i+p)) (τ z)) y := by
  obtain ⟨M, hM, h⟩ := test_fibres hw hτ hD hK p
  choose A hA hAv using h
  obtain ⟨C, _, hC⟩ := exists_reindex A p M hM hA
  have hc (f : V₂ μ) (i : ℤ) : ∀ᵐ y ∂μ, (C f i) y =
      D.indicator (fun z => ((w z i / w (τ z) (i+p) : ℝ) : ℂ) * (f (i+p)) (τ z)) y := by
    rw [hC]
    exact hAv i (f (i+p))
  refine ⟨C, ?_, hc⟩
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1, by omega⟩
  change C (T f) (i+1) = T (C f) (i+1)
  apply Lp.ext
  filter_upwards [hc (T f) (i+1), hT (C f) i, hc f i,
    hτ.quasiMeasurePreserving.ae (hT f (i+p))] with y h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃]
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
      show i+1+p = i+p+1 by omega, h₄]
    exact cancel_test_weights (hw.1 _ _) (hw.1 _ _) (hw.1 _ _) s _
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

end IBWS
