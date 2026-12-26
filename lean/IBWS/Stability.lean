module

public import IBWS.Power
public import IBWS.SpecB
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Strong stability in both time directions

After reindexing by the displacement, each coordinate is a bounded
multiplier of the corresponding input. Dominated convergence applies
first on the measure space and then to the sum over the integers.
-/

noncomputable section
open Filter MeasureTheory
open ContinuousLinearMap (adjoint)
open scoped Topology

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- Dominated convergence for a sequence of contractions on a single fibre. -/
private theorem fibre_limit (v : H₂ μ) (u : ℕ → H₂ μ) (a : ℕ → α → ℝ)
    (ha : ∀ n x, 0 ≤ a n x ∧ a n x ≤ 1)
    (hu : ∀ n, ∀ᵐ x ∂μ, u n x = (a n x : ℂ) * v x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 0)) :
    Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 0) ∧ ∀ n, ‖u n‖ ≤ ‖v‖ := by
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖u n x‖ ≤ ‖v x‖ := by
    filter_upwards [hu n] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha n x).2
  refine ⟨?_, fun n => Lp.norm_le_norm_of_ae_le (hb n)⟩
  have hi (w : H₂ μ) : Integrable (fun x => ‖w x‖ ^ 2) μ :=
    (Lp.memLp w).norm.integrable_sq
  have he (w : H₂ μ) : (∫ x, ‖w x‖ ^ 2 ∂μ) = ‖w‖ ^ 2 := by
    simpa only [← L2.inner_def, inner_self_eq_norm_sq] using
      integral_re (L2.integrable_inner (𝕜 := ℂ) w w)
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖‖u n x‖ ^ 2‖ ≤ ‖v x‖ ^ 2 := by
    filter_upwards [hb n] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖u n x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ht, ae_all_iff.mpr hu] with x hx hu'
    simp_rw [hu']
    simpa using ((hx.ofReal.mul_const (v x)).norm.pow 2)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖u n x‖ ^ 2) (f := fun _ => (0 : ℝ)) _ (fun n => (hi (u n)).1)
    (hi v) hdom hlim
  simpa only [he, integral_zero] using h

/-- Reindexing the output allows the dominating sequence to be fixed. -/
private theorem seq_limit (f : V₂ μ) (g : ℕ → V₂ μ) (e : ℕ → ℤ ≃ ℤ)
    (a : ℕ → ℤ → α → ℝ)
    (ha : ∀ n i x, 0 ≤ a n i x ∧ a n i x ≤ 1)
    (hg : ∀ n i, ∀ᵐ x ∂μ, (g n (e n i)) x = (a n i x : ℂ) * (f i) x)
    (ht : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n => a n i x) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  have h (i : ℤ) := fibre_limit (f i) (fun n => g n (e n i)) (fun n => a n i)
    (fun n => ha n i) (fun n => hg n i) (ht i)
  have hs (v : V₂ μ) : HasSum (fun i => ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
    simpa using lp.hasSum_norm (by simp) v
  have hsum (n : ℕ) : (∑' i, ‖g n (e n i)‖ ^ 2) = ‖g n‖ ^ 2 :=
    ((e n).tsum_eq (fun i => ‖g n i‖ ^ 2)).trans (hs (g n)).tsum_eq
  have hb (n : ℕ) (i : ℤ) : ‖‖g n (e n i)‖ ^ 2‖ ≤ ‖f i‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((h i).2 n) _
  have ht' := tendsto_tsum_of_dominated_convergence
    (f := fun n i => ‖g n (e n i)‖ ^ 2) (g := fun _ => (0 : ℝ))
    (hs f).summable (fun i => (h i).1) (.of_forall hb)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [hsum, tsum_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht'.sqrt

/-- If the scalar potential decays at positive infinity and diverges at
negative infinity, the contractive shift and its adjoint are both strongly stable. -/
theorem stable_pair {w : α → ℤ → ℝ} {T : V₂ μ →L[ℂ] V₂ μ}
    (hw : UniformWeights w) (ha : ∀ x, Antitone (w x)) (hT : Realizes T w 1)
    (ht : ∀ᵐ x ∂μ, Tendsto (w x) atTop (𝓝 0) ∧ Tendsto (w x) atBot atTop) :
    StronglyStable T ∧ StronglyStable (adjoint T) := by
  constructor
  · intro f
    refine seq_limit f _ (fun n => Equiv.addRight (n : ℤ))
      (fun n i x => w x (i+n) / w x i) ?_ (fun n i => shift_pow_coord hw hT f i n) ?_
    · intro n i x
      exact ⟨div_nonneg (hw.1 x _).le (hw.1 x _).le,
        (div_le_one (hw.1 x _)).mpr (ha x (by omega))⟩
    · intro i
      have hi : Tendsto (fun n : ℕ => i + n) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (b-i).toNat] with n hn
        omega
      filter_upwards [ht] with x hx
      simpa only [Function.comp_def, zero_div] using (hx.1.comp hi).div_const (w x i)
  · intro f
    refine seq_limit f _ (fun n => Equiv.subRight (n : ℤ))
      (fun n i x => w x i / w x (i-n)) ?_ (fun n i => adjoint_pow_coord hw hT f i n) ?_
    · intro n i x
      exact ⟨div_nonneg (hw.1 x _).le (hw.1 x _).le,
        (div_le_one (hw.1 x _)).mpr (ha x (by omega))⟩
    · intro i
      have hi : Tendsto (fun n : ℕ => i - n) atTop atBot := by
        refine tendsto_atBot.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (i-b).toNat] with n hn
        omega
      filter_upwards [ht] with x hx
      exact (hx.2.comp hi).const_div_atTop (w x i)

end IBWS
