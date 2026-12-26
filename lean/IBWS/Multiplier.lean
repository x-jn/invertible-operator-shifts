module

public import IBWS.Common
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-! Real multiplication operators on the complex Hilbert fibre.
The pointwise descriptions below concern representatives only almost everywhere.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}
variable {A B : H₂ μ →L[ℂ] H₂ μ} {a b : α → ℝ}

/-- An operator given by pointwise multiplication by a real function. -/
abbrev IsMult (A : H₂ μ →L[ℂ] H₂ μ) (a : α → ℝ) : Prop :=
  ∀ v : H₂ μ, ∀ᵐ x ∂μ, (A v) x = (a x : ℂ) * v x

theorem mult_norm_le (hA : IsMult A a) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, |a x| ≤ M) : ‖A‖ ≤ M := by
  apply A.opNorm_le_bound hM
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hA v] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-- Multiplication on L², obtained from the continuous L∞ × L² → L² pairing. -/
theorem exists_mult (a : α → ℝ) (M : ℝ) (ha : Measurable a)
    (hM : 0 ≤ M) (hb : ∀ x, |a x| ≤ M) :
    ∃ A : H₂ μ →L[ℂ] H₂ μ, ‖A‖ ≤ M ∧ IsMult A a := by
  have ha' : MemLp (fun x => (a x : ℂ)) ∞ μ := by
    apply memLp_top_of_bound (Complex.measurable_ofReal.comp ha).aestronglyMeasurable M
    exact .of_forall fun x => by simpa using hb x
  let f : Lp ℂ ∞ μ := ha'.toLp _
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let A := mul.holderL μ ∞ 2 2 f
  have hA : IsMult A a := by
    intro v
    filter_upwards [mul.coeFn_holder (r := 2) f v, ha'.coeFn_toLp] with x h h'
    change (A v) x = f x * v x at h
    exact h.trans (congrArg (· * v x) h')
  exact ⟨A, mult_norm_le hA hM hb, hA⟩

theorem mult_ext (hA : IsMult A a) (hB : IsMult B a) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [hA v, hB v] with x hx hy
  exact hx.trans hy.symm

theorem mult_comp (hA : IsMult A a) (hB : IsMult B b) :
    IsMult (A ∘L B) (fun x => a x * b x) := by
  intro v
  filter_upwards [hA (B v), hB v] with x hx hy
  rw [ContinuousLinearMap.comp_apply, hx, hy, Complex.ofReal_mul, mul_assoc]

theorem mult_comm (hA : IsMult A a) (hB : IsMult B b) : A ∘L B = B ∘L A := by
  apply mult_ext (mult_comp hA hB)
  simpa only [mul_comm] using (mult_comp hB hA)

theorem mult_symm (hA : IsMult A a) (v w : H₂ μ) :
    inner ℂ (A v) w = inner ℂ v (A w) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA v, hA w] with x hx hy
  rw [hx, hy, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- The quadratic form inherits both pointwise bounds of the multiplier. -/
theorem mult_bounds (hA : IsMult A a) {l u : ℝ} (h : ∀ x, l ≤ a x ∧ a x ≤ u)
    (v : H₂ μ) :
    l * ‖v‖^2 ≤ (inner ℂ (A v) v).re ∧ (inner ℂ (A v) v).re ≤ u * ‖v‖^2 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) v v
  have hj := L2.integrable_inner (𝕜 := ℂ) (A v) v
  have e : ∀ᵐ x ∂μ, RCLike.re (inner ℂ ((A v) x) (v x)) =
      a x * RCLike.re (inner ℂ (v x) (v x)) := by
    filter_upwards [hA v] with x hx
    rw [hx, ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal]
    exact RCLike.re_ofReal_mul _ _
  change l * ‖v‖^2 ≤ RCLike.re (inner ℂ (A v) v) ∧
    RCLike.re (inner ℂ (A v) v) ≤ u * ‖v‖^2
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def, L2.inner_def, ← integral_re hi,
      ← integral_re hj, ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hi.re.const_mul l) hj.re
    filter_upwards [e] with x hx
    rw [hx, inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (h x).1 (sq_nonneg _)
  · apply integral_mono_ae hj.re (hi.re.const_mul u)
    filter_upwards [e] with x hx
    rw [hx, inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (h x).2 (sq_nonneg _)

/-- A positive-measure level set yields an actual eigenvector in L². -/
theorem mult_eigen [IsFiniteMeasure μ] (hA : IsMult A a) (ha : Measurable a)
    {c : ℝ} (hc : 0 < μ {x | a x = c}) :
    ∃ v : H₂ μ, v ≠ 0 ∧ A v = (c : ℂ) • v := by
  let E := {x | a x = c}
  have hE : MeasurableSet E := measurableSet_eq_fun ha measurable_const
  have hfin : μ E ≠ ∞ := measure_ne_top μ E
  let v := indicatorConstLp 2 hE hfin (1 : ℂ)
  refine ⟨v, ?_, ?_⟩
  · apply norm_pos_iff.mp
    have hp : 0 < μ.real E := ENNReal.toReal_pos hc.ne' hfin
    dsimp [v]
    rw [norm_indicatorConstLp (by norm_num) (by finiteness), norm_one, one_mul]
    exact Real.rpow_pos_of_pos hp _
  · have hv : ⇑v =ᵐ[μ] E.indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
    apply Lp.ext
    filter_upwards [hA v, hv, Lp.coeFn_smul (c : ℂ) v] with x hx he hs
    rw [hx, hs, Pi.smul_apply, smul_eq_mul]
    by_cases hxE : x ∈ E
    · rw [show a x = c from hxE]
    · rw [he, Set.indicator_of_notMem hxE, mul_zero, mul_zero]

theorem mult_eigen_le_norm [IsFiniteMeasure μ] (hA : IsMult A a) (ha : Measurable a)
    {c : ℝ} (hc : 0 < μ {x | a x = c}) : |c| ≤ ‖A‖ := by
  obtain ⟨v, hv, he⟩ := mult_eigen hA ha hc
  have h := A.le_opNorm v
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)

end IBWS
