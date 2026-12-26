module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # A common circle for two analytic functions

Poisson–Jensen converts separate pointwise lower bounds inside a half-disk
into two lower bounds for ordinary logarithmic means on the same circle.
A simultaneous rescaling handles the convention `Real.log 0 = 0` directly.
-/

noncomputable section
open Metric Real MeromorphicOn InnerProductSpace
open scoped ComplexConjugate

namespace IBWS

private theorem log_factor_nonneg {w z : ℂ} {R : ℝ} (hw : ‖w‖ < R) (hz : ‖z‖ < R) :
    0 ≤ log ‖Complex.canonicalFactor R w z‖ := by
  have hi : ‖(R : ℂ)^2 - conj w * z‖^2 - ‖(R : ℂ) * (z - w)‖^2 =
      (R^2 - ‖w‖^2) * (R^2 - ‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, sq]
    ring
  have hw' : 0 ≤ R^2 - ‖w‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw.le _)
  have hz' : 0 ≤ R^2 - ‖z‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz.le _)
  rw [Complex.canonicalFactor_apply, norm_div]
  by_cases ht : ‖(R : ℂ) * (z - w)‖ = 0
  · rw [ht, div_zero, log_zero]
  apply log_nonneg
  rw [le_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)), one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (sub_nonneg.mp (hi.symm ▸ mul_nonneg hw' hz'))

private theorem log_le_poisson_mean {R : ℝ} {d q : ℂ} {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall d R)) (hq : q ∈ ball d R) (hne : f q ≠ 0) :
    log ‖f q‖ ≤ circleAverage (poissonKernel d q • (fun z => log ‖f z‖)) d R := by
  have hqa := ha q (ball_subset_closedBall hq)
  have ho := hqa.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
  have hj := ha.meromorphicOn.log_norm_meromorphicTrailingCoeffAt hq ho
  rw [hqa.meromorphicTrailingCoeffAt_of_ne_zero hne] at hj
  rw [hj]
  apply sub_le_self
  refine finsum_nonneg fun i => ?_
  by_cases hi : i ∈ ball d R
  · have hi' : 0 ≤ divisor f (ball d R) i := (ha.mono ball_subset_closedBall).divisor_nonneg i
    exact mul_nonneg (by exact_mod_cast hi')
      (log_factor_nonneg (mem_ball_iff_norm.mp hi) (mem_ball_iff_norm.mp hq))
  · simp [hi]

private theorem kernel_lower {R : ℝ} {d q z : ℂ} (hR : 0 < R)
    (hq : ‖q - d‖ ≤ R/2) (hz : z ∈ sphere d |R|) :
    1/4 ≤ poissonKernel d q z := by
  rw [mem_sphere_iff_norm, abs_of_pos hR] at hz
  have hpos : 0 < ‖(z - d) - (q - d)‖ := by
    linarith [norm_sub_norm_le (z-d) (q-d)]
  have hden : ‖(z - d) - (q - d)‖ ≤ 3*R/2 := by
    linarith [norm_sub_le (z-d) (q-d)]
  rw [poissonKernel_def, hz, le_div_iff₀ (pow_pos hpos _)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hq 2, pow_le_pow_left₀ hpos.le hden 2]

private theorem log_upper {U : ℝ} {w : ℂ} (hU : 0 ≤ U) (hw : ‖w‖ ≤ exp U) :
    log ‖w‖ ≤ U := by
  rcases eq_zero_or_norm_pos w with hw' | hw'
  · simpa [hw'] using hU
  · exact (log_le_iff_le_exp hw').mpr hw

private theorem log_mean_lower {R U K : ℝ} {d q : ℂ} {f : ℂ → ℂ}
    (hR : 0 < R) (hU : 0 ≤ U) (ha : AnalyticOnNhd ℂ f (closedBall d R))
    (hb : ∀ z ∈ sphere d |R|, ‖f z‖ ≤ exp U)
    (hq : ‖q - d‖ ≤ R/2) (hval : exp (U-K) ≤ ‖f q‖) :
    CircleIntegrable (fun z => log ‖f z‖) d R ∧
    U - 4*K ≤ circleAverage (fun z => log ‖f z‖) d R := by
  let u := fun z => log ‖f z‖
  have hi : CircleIntegrable u d R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    refine ha.meromorphicOn.mono_set ?_
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  refine ⟨hi, ?_⟩
  have hq' : q ∈ ball d R := mem_ball_iff_norm.mpr (by linarith)
  have hpos := (exp_pos _).trans_le hval
  have hj := ((le_log_iff_exp_le hpos).mpr hval).trans
    (log_le_poisson_mean ha hq' (norm_pos_iff.mp hpos))
  have hcont : ContinuousOn (poissonKernel d q) (sphere d |R|) := by
    apply continuousOn_poissonKernel_sphere
    rw [mem_sphere_iff_norm, abs_of_pos hR]
    linarith
  have hu := circleIntegrable_const U d R
  have hp : circleAverage (poissonKernel d q • (fun _ : ℂ => U)) d R = U :=
    (harmonicOnNhd_const U).circleAverage_poissonKernel_smul hq'
  have hcomp := circleAverage_mono
    ((hu.sub hi).const_smul (a := (1/4 : ℝ)))
    ((hu.continuousOn_smul hcont).sub (hi.continuousOn_smul hcont)) (by
      intro z hz
      change 1/4 * (U - log ‖f z‖) ≤ poissonKernel d q z * U - poissonKernel d q z * log ‖f z‖
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right (kernel_lower hR hq hz)
        (sub_nonneg.mpr (log_upper hU (hb z hz))))
  rw [circleAverage_smul, smul_eq_mul, circleAverage_sub hu hi, circleAverage_const,
    circleAverage_sub (hu.continuousOn_smul hcont) (hi.continuousOn_smul hcont), hp] at hcomp
  dsimp only [u] at hcomp
  linarith

private theorem joint_circle_aux {f g : ℂ → ℂ} {d : ℂ} {R U K L : ℝ}
    (hR : 0 < R) (hU : 0 ≤ U) (hL : U ≤ L)
    (hfa : AnalyticOnNhd ℂ f (closedBall d R))
    (hga : AnalyticOnNhd ℂ g (closedBall d R))
    (hfb : ∀ z ∈ sphere d |R|, ‖f z‖ ≤ exp U)
    (hgb : ∀ z ∈ sphere d |R|, ‖g z‖ ≤ exp U)
    (hf : ∃ q : ℂ, ‖q - d‖ ≤ R/2 ∧ exp (U-K) ≤ ‖f q‖)
    (hg : ∃ q : ℂ, ‖q - d‖ ≤ R/2 ∧ exp (U-K) ≤ ‖g q‖)
    (hprod : ∀ z ∈ sphere d |R|, ‖f z * g z‖ ≤ exp L) :
    2*U - 8*K ≤ L := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  obtain ⟨hif, hmf⟩ := log_mean_lower hR hU hfa hfb hp hpf
  obtain ⟨hig, hmg⟩ := log_mean_lower hR hU hga hgb hq hqg
  have hupper := circleAverage_mono_on_of_le_circle (a := L) (hif.add hig) (by
    intro z hz
    change log ‖f z‖ + log ‖g z‖ ≤ L
    by_cases hfz : f z = 0
    · rw [hfz, norm_zero, log_zero, zero_add]
      exact (log_upper hU (hgb z hz)).trans hL
    by_cases hgz : g z = 0
    · rw [hgz, norm_zero, log_zero, add_zero]
      exact (log_upper hU (hfb z hz)).trans hL
    rw [← log_mul (norm_ne_zero_iff.mpr hfz) (norm_ne_zero_iff.mpr hgz), ← norm_mul]
    exact log_upper (hU.trans hL) (hprod z hz))
  rw [circleAverage_add hif hig] at hupper
  linarith

private def scaled (A : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := (exp A : ℂ) * f z

private theorem norm_scaled (A : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖scaled A f z‖ = exp A * ‖f z‖ := by
  rw [scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

private theorem scaled_bounds {c U K : ℝ} (hc : 0 < c) (A : ℝ) {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → ‖f z‖ ≤ exp U)
    (hf : ∃ q : ℂ, ‖q-1‖ ≤ c/32 ∧ exp (U-K) ≤ ‖f q‖) :
    AnalyticOnNhd ℂ (scaled A f) (closedBall 1 (c/16)) ∧
    (∀ z ∈ sphere (1 : ℂ) |c/16|, ‖scaled A f z‖ ≤ exp (A+U)) ∧
    (∃ q : ℂ, ‖q-1‖ ≤ c/16/2 ∧ exp (A+U-K) ≤ ‖scaled A f q‖) := by
  have hclose (z : ℂ) (hz : ‖z - 1‖ ≤ c/16) : |‖z‖ - 1| ≤ c/8 := by
    have h := abs_norm_sub_norm_le z 1
    rw [norm_one] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact analyticAt_const.mul (ha _ (hclose _ (mem_closedBall_iff_norm.mp hz)))
  · intro z hz
    rw [mem_sphere_iff_norm, abs_of_pos (by positivity : 0 < c/16)] at hz
    rw [norm_scaled, exp_add]
    exact mul_le_mul_of_nonneg_left (hb z (hclose _ hz.le)) (exp_pos _).le
  · obtain ⟨q, hq, hval⟩ := hf
    refine ⟨q, by linarith, ?_⟩
    rw [norm_scaled, add_sub_assoc, exp_add]
    exact mul_le_mul_of_nonneg_left hval (exp_pos _).le

/-- Upper control on the product on the common disk forces a bound on the
deficit in the individual lower estimates at two possibly different points. -/
public theorem joint_center (f g : ℂ → ℂ) (c U K L : ℝ)
    (hc : 0 < c) (_hc1 : c ≤ 1) (_hK : 0 ≤ K)
    (hfa : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → AnalyticAt ℂ f z)
    (hga : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → AnalyticAt ℂ g z)
    (hfb : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → ‖f z‖ ≤ exp U)
    (hgb : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → ‖g z‖ ≤ exp U)
    (hf : ∃ q : ℂ, ‖q-1‖ ≤ c/32 ∧ exp (U-K) ≤ ‖f q‖)
    (hg : ∃ q : ℂ, ‖q-1‖ ≤ c/32 ∧ exp (U-K) ≤ ‖g q‖)
    (hprod : ∀ z : ℂ, ‖z-1‖ ≤ c/16 → ‖f z * g z‖ ≤ exp L) :
    2*U - 8*K ≤ L := by
  -- This shift makes the logarithmic upper bounds nonnegative and ordered
  -- even when either function vanishes at points of the circle.
  let A := max (-U) (U-L)
  have hA : 0 ≤ A+U := by linarith [show -U ≤ A from le_max_left _ _]
  have hB : A+U ≤ 2*A+L := by linarith [show U-L ≤ A from le_max_right _ _]
  obtain ⟨hfa', hfb', hf'⟩ := scaled_bounds hc A hfa hfb hf
  obtain ⟨hga', hgb', hg'⟩ := scaled_bounds hc A hga hgb hg
  have hm : ∀ z ∈ sphere (1 : ℂ) |c/16|, ‖scaled A f z * scaled A g z‖ ≤ exp (2*A+L) := by
    intro z hz
    rw [mem_sphere_iff_norm, abs_of_pos (by positivity : 0 < c/16)] at hz
    rw [norm_mul, norm_scaled, norm_scaled, two_mul, exp_add, exp_add]
    calc
      _ = exp A * exp A * ‖f z * g z‖ := by rw [norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod z hz.le) (by positivity)
  have hh := joint_circle_aux (by positivity) hA hB hfa' hga' hfb' hgb' hf' hg' hm
  linarith

private theorem center_mean {g : ℂ → ℂ} {d : ℂ} {R : ℝ} (hr : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall d R)) (hne : g d ≠ 0) :
    log ‖g d‖ ≤ circleAverage (fun z => log ‖g z‖) d R := by
  refine (log_le_poisson_mean hg (mem_ball_self hr) hne).trans_eq ?_
  refine circleAverage_congr_sphere fun z hz => ?_
  rw [mem_sphere_iff_norm, abs_of_pos hr] at hz
  have hp : poissonKernel d d z = 1 := by
    simp [poissonKernel_def, hz, hr.ne']
  change poissonKernel d d z * log ‖g z‖ = log ‖g z‖
  rw [hp, one_mul]

private theorem disk_division_aux {f g : ℂ → ℂ} {d q : ℂ} {R U B L : ℝ}
    (hr : 0 < R) (hu : 0 ≤ U) (hul : U ≤ L)
    (hf : AnalyticOnNhd ℂ f (closedBall d R)) (hg : AnalyticOnNhd ℂ g (closedBall d R))
    (hU : ∀ z ∈ closedBall d R, ‖f z‖ ≤ exp U)
    (hV : ∀ z ∈ closedBall d R, ‖g z‖ ≤ exp L)
    (hq : ‖q-d‖ ≤ R/2) (hb : exp (-B) ≤ ‖f q‖)
    (hprod : ∀ z ∈ closedBall d R, ‖f z * g z‖ ≤ exp L) :
    ‖g d‖ ≤ exp (L + 3*U + 4*B) := by
  by_cases hne : g d = 0
  · rw [hne, norm_zero]
    exact (exp_pos _).le
  have hs : sphere d |R| ⊆ closedBall d R := by
    rw [abs_of_pos hr]
    exact sphere_subset_closedBall
  obtain ⟨hif, hmf⟩ := log_mean_lower (K := U+B) hr hu hf
    (fun z hz => hU z (hs hz)) hq (by rwa [show U - (U+B) = -B by ring])
  have hig := (hg.mono hs).meromorphicOn.circleIntegrable_log_norm
  have hmg := center_mean hr hg hne
  have hupper := circleAverage_mono_on_of_le_circle (a := L) (hif.add hig) (by
    intro z hz
    change log ‖f z‖ + log ‖g z‖ ≤ L
    by_cases hfz : f z = 0
    · rw [hfz, norm_zero, log_zero, zero_add]
      exact log_upper (hu.trans hul) (hV z (hs hz))
    by_cases hgz : g z = 0
    · rw [hgz, norm_zero, log_zero, add_zero]
      exact (log_upper hu (hU z (hs hz))).trans hul
    rw [← log_mul (norm_ne_zero_iff.mpr hfz) (norm_ne_zero_iff.mpr hgz), ← norm_mul]
    exact log_upper (hu.trans hul) (hprod z (hs hz)))
  rw [circleAverage_add hif hig] at hupper
  apply (log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp
  linarith

/-- Bound the second factor at the center from an upper bound on the product
and one value of the first factor in the half-disk. No nonvanishing hypothesis
on the rest of the disk is required. -/
public theorem disk_division {f g : ℂ → ℂ} {d q : ℂ} {R U B L : ℝ}
    (hr : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall d R))
    (hg : AnalyticOnNhd ℂ g (closedBall d R))
    (hU : ∀ z ∈ closedBall d R, ‖f z‖ ≤ exp U)
    (hq : ‖q-d‖ ≤ R/2) (hb : exp (-B) ≤ ‖f q‖)
    (hprod : ∀ z ∈ closedBall d R, ‖f z * g z‖ ≤ exp L) :
    ‖g d‖ ≤ exp (L + 3*U + 4*B) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall d R).exists_bound_of_continuousOn hg.continuousOn
  let A := max (-U) (max (U-L) (M-L))
  have hA : 0 ≤ A+U := by linarith [show -U ≤ A from le_max_left _ _]
  have hB : A+U ≤ 2*A+L := by
    linarith [show U-L ≤ A from (le_max_left _ _).trans (le_max_right _ _)]
  have hC : A+M ≤ 2*A+L := by
    linarith [show M-L ≤ A from (le_max_right _ _).trans (le_max_right _ _)]
  have hfs : AnalyticOnNhd ℂ (scaled A f) (closedBall d R) :=
    fun z hz => analyticAt_const.mul (hf z hz)
  have hgs : AnalyticOnNhd ℂ (scaled A g) (closedBall d R) :=
    fun z hz => analyticAt_const.mul (hg z hz)
  have hUs : ∀ z ∈ closedBall d R, ‖scaled A f z‖ ≤ exp (A+U) := by
    intro z hz
    rw [norm_scaled, exp_add]
    exact mul_le_mul_of_nonneg_left (hU z hz) (exp_pos _).le
  have hVs : ∀ z ∈ closedBall d R, ‖scaled A g z‖ ≤ exp (2*A+L) := by
    intro z hz
    refine le_trans ?_ (exp_le_exp.mpr hC)
    rw [norm_scaled, exp_add]
    exact mul_le_mul_of_nonneg_left ((hM z hz).trans (by linarith [add_one_le_exp M]))
      (exp_pos _).le
  have hbs : exp (-(B-A)) ≤ ‖scaled A f q‖ := by
    rw [norm_scaled, neg_sub, sub_eq_add_neg, exp_add]
    exact mul_le_mul_of_nonneg_left hb (exp_pos _).le
  have hps : ∀ z ∈ closedBall d R, ‖scaled A f z * scaled A g z‖ ≤ exp (2*A+L) := by
    intro z hz
    rw [norm_mul, norm_scaled, norm_scaled, two_mul, exp_add, exp_add]
    calc
      _ = exp A * exp A * ‖f z * g z‖ := by rw [norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod z hz) (by positivity)
  have hm := disk_division_aux hr hA hB hfs hgs hUs hVs hq hbs hps
  rw [norm_scaled, show 2*A+L + 3*(A+U) + 4*(B-A) = A + (L + 3*U + 4*B) by ring,
    exp_add] at hm
  exact (mul_le_mul_iff_right₀ (exp_pos A)).mp hm

end IBWS
