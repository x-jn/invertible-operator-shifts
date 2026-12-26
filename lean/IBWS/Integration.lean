module

public import IBWS.Common
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Disintegration of the inner product

The chosen L² representatives are measurable. We estimate the sum of the
integrals of the absolute values before taking any pointwise series. This
also gives a full measure set of absolutely convergent scalar series. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- An actual coordinate representative of a nonzero vector is nonzero on a
measurable set of positive measure. -/
theorem nonzero_coord {v : V₂ μ} (hv : v ≠ 0) :
    ∃ i : ℤ, MeasurableSet {x | (v i) x ≠ 0} ∧ 0 < μ {x | (v i) x ≠ 0} := by
  have hi : ∃ i : ℤ, v i ≠ 0 := by
    by_contra! h
    exact hv (lp.ext (funext h))
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, (measurableSet_eq_fun (Lp.stronglyMeasurable (v i)).measurable
    measurable_const).compl, pos_iff_ne_zero.mpr ?_⟩
  exact fun he => hi (Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr he))

private theorem sq_integral (w : H₂ μ) : (∫ x, ‖w x‖ ^ 2 ∂μ) = ‖w‖ ^ 2 := by
  simpa only [← L2.inner_def, inner_self_eq_norm_sq] using
    integral_re (L2.integrable_inner (𝕜 := ℂ) w w)

private theorem sq_integrable (w : H₂ μ) : Integrable (fun x => ‖w x‖ ^ 2) μ :=
  (Lp.memLp w).norm.integrable_sq

private theorem sq_summable (v : V₂ μ) : Summable fun i : ℤ => ‖v i‖ ^ 2 := by
  simpa using (lp.hasSum_norm (by simp) v).summable

/-- Absolute estimate permitting the Bochner integral and the bilateral sum
to be exchanged. Neither representative needs a pointwise uniform bound. -/
theorem summable_integral_pair (u v : V₂ μ) :
    Summable fun i : ℤ => ∫ x, ‖inner ℂ ((u i) x) ((v i) x)‖ ∂μ := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    ?_ ((sq_summable u).add (sq_summable v))
  intro i
  rw [← sq_integral, ← sq_integral, ← integral_add (sq_integrable _) (sq_integrable _)]
  apply integral_mono (L2.integrable_inner (𝕜 := ℂ) (u i) (v i)).norm
    ((sq_integrable _).add (sq_integrable _))
  intro x
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
    (norm_nonneg _)).trans (two_mul_le_add_sq _ _)

theorem pair_integral (u v : V₂ μ) :
    Integrable (fun x => ∑' i : ℤ, inner ℂ ((u i) x) ((v i) x)) μ ∧
    inner ℂ u v = (∫ x, ∑' i : ℤ, inner ℂ ((u i) x) ((v i) x) ∂μ) ∧
    ∀ᵐ x ∂μ, Summable (fun i : ℤ => inner ℂ ((u i) x) ((v i) x)) := by
  let z (i : ℤ) (x : α) := inner ℂ ((u i) x) ((v i) x)
  have hz (i : ℤ) : Integrable (z i) μ := L2.integrable_inner (u i) (v i)
  have hs : Summable (fun i => ∫ x, ‖z i x‖ ∂μ) := summable_integral_pair u v
  have hm (i : ℤ) : AEMeasurable (fun x => ‖z i x‖ₑ) μ := (hz i).1.eNorm
  have hfin : (∫⁻ x, ∑' i, ‖z i x‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hz _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg
      (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨AEStronglyMeasurable.tsum (fun i => (hz i).1), ?_⟩, ?_, ?_⟩
  · exact lt_of_le_of_lt (lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm))
      (lt_top_iff_ne_top.mpr hfin)
  · exact integral_tsum_of_summable_integral_norm hz hs
  · filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
    have hnorm : Summable (fun i => ‖z i x‖) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun i => ‖z i x‖₊) |>.mp hx.ne
    exact hnorm.of_norm

/-- Almost every fibre is an actual square-summable complex sequence. -/
theorem ae_l2 (v : V₂ μ) : ∀ᵐ x ∂μ, Summable (fun i : ℤ => ‖(v i) x‖ ^ 2) := by
  filter_upwards [(pair_integral v v).2.2] with x hx
  simpa only [inner_self_eq_norm_sq] using (RCLike.hasSum_re ℂ hx.hasSum).summable

end IBWS
