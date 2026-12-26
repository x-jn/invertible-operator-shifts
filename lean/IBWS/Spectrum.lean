module

public import IBWS.SpecB
public import IBWS.Shift
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section

/-! # Spectrum of the near-unitary bilateral shift

An upper bound on the logarithmic growth of the inverse excludes the open
unit disk. Coordinatewise multiplication by integer powers of a unimodular
scalar implements every rotation by similarity.
-/

noncomputable section
open Filter
open scoped Topology
namespace IBWS

/-- Subexponential norm growth in the form provided by the weight estimates
forces every spectral value into the closed unit disk. -/
theorem LogGrowth.norm_le_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {R : E →L[ℂ] E} (hg : LogGrowth R)
    {z : ℂ} (hz : z ∈ spectrum ℂ R) : ‖z‖ ≤ 1 := by
  obtain ⟨_, u, _, _, h⟩ := hg
  by_contra! hlarge
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => u / Real.log (n + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)
  obtain ⟨n, ⟨_, hu⟩, hlt, hn⟩ :=
    (h.and ((hlim.eventually_lt_const (Real.log_pos hlarge)).and
      (eventually_gt_atTop 0))).exists
  have hpow : ‖z‖ ^ n ≤ ‖R ^ n‖ := by
    rw [← norm_pow]
    exact spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow R n hz)
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hlarge) n) hpow
  rw [Real.log_pow, mul_comm] at hlog
  have hlt' := mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  rw [div_mul_eq_mul_div] at hlt'
  exact (hlog.trans hu).not_gt hlt'

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem exists_diagonal (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ D : Seq H →L[ℂ] Seq H, ∀ (x : Seq H) (i : ℤ), D x i = z ^ i • x i := by
  let A (i : ℤ) := z ^ i • (1 : H →L[ℂ] H)
  have hA (i : ℤ) : ‖A i‖ ≤ 1 := by
    dsimp only [A]
    rw [norm_smul, norm_zpow, hz, one_zpow, one_mul]
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨D, _, hD⟩ := exists_reindex A 0 1 zero_le_one hA
  refine ⟨D, fun x i => ?_⟩
  rw [hD, add_zero]
  rfl

/-- Similarity of a right shift to all of its unimodular multiples. -/
theorem spectrum_rotate (A : ℤ → H →L[ℂ] H) (T : Seq H →L[ℂ] Seq H)
    (hT : ∀ (x : Seq H) (i : ℤ), T x (i+1) = A i (x i))
    (z : ℂ) (hz : ‖z‖ = 1) : spectrum ℂ (z • T) = spectrum ℂ T := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  obtain ⟨D, hD⟩ := exists_diagonal (H := H) z hz
  obtain ⟨F, hF⟩ := exists_diagonal (H := H) z⁻¹ (by rw [norm_inv, hz, inv_one])
  have hDF : D * F = 1 := by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
    change D (F x) i = x i
    rw [hD, hF, inv_zpow, smul_smul, mul_inv_cancel₀ (zpow_ne_zero i hz0), one_smul]
  have hFD : F * D = 1 := by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
    change F (D x) i = x i
    rw [hF, hD, inv_zpow, smul_smul, inv_mul_cancel₀ (zpow_ne_zero i hz0), one_smul]
  have hDT : D * T = (z • T) * D := by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
    change D (T x) (j+1) = z • T (D x) (j+1)
    rw [hD, hT, hT, hD, map_smul, smul_smul, zpow_add₀ hz0, zpow_one, mul_comm]
  let U : (Seq H →L[ℂ] Seq H)ˣ := ⟨D, F, hDF, hFD⟩
  have hconj : (U : Seq H →L[ℂ] Seq H) * T * (↑U⁻¹ : Seq H →L[ℂ] Seq H) = z • T := by
    change D * T * F = z • T
    rw [hDT, mul_assoc, hDF, mul_one]
  rw [← hconj, spectrum.units_conjugate]

private theorem spectrum_of_rotation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] [CompleteSpace E] (T R : E →L[ℂ] E)
    (rot : ∀ z : ℂ, ‖z‖ = 1 → spectrum ℂ (z • T) = spectrum ℂ T)
    (hRT : R ∘L T = 1) (hTR : T ∘L R = 1)
    (hn : ‖T‖ ≤ 1) (hg : LogGrowth R) :
    spectrum ℂ T = {z : ℂ | ‖z‖ = 1} := by
  let U : (E →L[ℂ] E)ˣ := ⟨T, R, hTR, hRT⟩
  have hne {z : ℂ} (hz : z ∈ spectrum ℂ T) : z ≠ 0 := by
    rintro rfl
    exact U.zero_notMem_spectrum ℂ hz
  have hc {z : ℂ} (hz : z ∈ spectrum ℂ T) : ‖z‖ = 1 := by
    refine le_antisymm ((spectrum.norm_le_norm_of_mem hz).trans hn) ?_
    have hi : z⁻¹ ∈ spectrum ℂ R := spectrum.inv₀_mem_inv (a := U) hz
    rw [← inv_le_one₀ (norm_pos_iff.mpr (hne hz)), ← norm_inv]
    exact hg.norm_le_one hi
  ext z
  refine ⟨hc, fun hz => ?_⟩
  change ‖z‖ = 1 at hz
  obtain ⟨w, hw⟩ := spectrum.nonempty T
  have hzw : ‖z / w‖ = 1 := by rw [norm_div, hz, hc hw, div_one]
  let r := Units.mk0 (z / w) (norm_ne_zero_iff.mp (hzw.trans_ne one_ne_zero))
  have hr : z / w * w ∈ spectrum ℂ ((z / w) • T) :=
    (spectrum.smul_mem_smul_iff (r := r)).mpr hw
  rwa [rot _ hzw, div_mul_cancel₀ _ (hne hw)] at hr

variable [Nontrivial H] [CompleteSpace H]

/-- An invertible contractive bilateral shift with the stated inverse growth
has exactly the unit circle as its spectrum. -/
theorem spectrum_shift (A : ℤ → H →L[ℂ] H) (T R : Seq H →L[ℂ] Seq H)
    (hT : ∀ (x : Seq H) (i : ℤ), T x (i+1) = A i (x i))
    (hRT : R ∘L T = 1) (hTR : T ∘L R = 1)
    (hn : ‖T‖ ≤ 1) (hg : LogGrowth R) :
    spectrum ℂ T = {z : ℂ | ‖z‖ = 1} := by
  have : Nontrivial (Seq H) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine ⟨lp.single 2 0 v, 0, fun h => hv ?_⟩
    exact (lp.single_apply_self (E := fun _ : ℤ => H) 2 0 v).symm.trans
      (congrArg (fun x : Seq H => x 0) h)
  exact spectrum_of_rotation T R (spectrum_rotate A T hT) hRT hTR hn hg

end IBWS
