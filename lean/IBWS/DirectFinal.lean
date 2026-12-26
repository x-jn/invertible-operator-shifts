module

public import IBWS.DirectSpec

@[expose] public section

/-! # Extracting the bilateral coefficients after the second truncation

At radius `1 - a N / N` the cost of division is bounded by a fixed multiple
of `a N`. Choose the decay exponent once, leaving enough decay for Cauchy's
estimate at every degree up to `2 * N`. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {F b : ℤ → ℂ} {a : ℕ → ℝ}

/-- The disk of division stays in the belt and avoids the pole at zero. -/
private theorem belt_quotient {t U B P : ℝ} {L N : ℕ} {z : ℂ}
    (ht : 0 < t) (ht' : t ≤ 1/4) (hz : ‖z‖ = 1-t)
    (hb : Slow (cut b L)) (hf : Slow (cut F N))
    (hu : ∀ w : ℂ, Belt t w → ‖la b L w‖ ≤ exp U)
    (hl : Good (la b L) t B)
    (hp : ∀ w : ℂ, Belt t w → ‖la b L w * series (cut F N) w‖ ≤ exp P) :
    ‖series (cut F N) z‖ ≤ exp (P + 3*U + 4*B) := by
  have hr : 0 < 1-t := by linarith
  let ζ := z / ((1-t : ℝ) : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    rw [show ζ = _ from rfl, norm_div, Complex.norm_of_nonneg hr.le, hz, div_self hr.ne']
  have he : rad t ζ = z := by
    unfold rad ζ
    exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')
  obtain ⟨q,hq,hlow⟩ := hl ζ hζ
  rw [he] at hq
  have hdist (w : ℂ) (hw : w ∈ closedBall z (t/4)) : |‖w‖ - ‖z‖| ≤ t/4 :=
    (abs_norm_sub_norm_le w z).trans (mem_closedBall_iff_norm.mp hw)
  have hbelt (w : ℂ) (hw : w ∈ closedBall z (t/4)) : Belt t w := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hdist w hw)
    constructor <;> linarith
  have hunit (w : ℂ) (hw : w ∈ closedBall z (t/4)) : ‖w‖ < 1 := by
    linarith [(hbelt w hw).2]
  have han : AnalyticOnNhd ℂ (la b L) (closedBall z (t/4)) := by
    intro w hw
    have hn : w ≠ 0 := norm_pos_iff.mp (by linarith [(abs_le.mp (hdist w hw)).1])
    exact (hb.analytic (hunit w hw)).div (analyticAt_id.pow L) (pow_ne_zero _ hn)
  exact disk_division (by positivity : 0 < t/4) han (fun w hw => hf.analytic (hunit w hw))
    (fun w hw => hu w (hbelt w hw)) (by linarith) hlow (fun w hw => hp w (hbelt w hw))

/-- Eventual bounds suffice since the sought coefficient has degree `N + k`
in every sufficiently late truncation. -/
private theorem extract_late (ha : Regular a) (hf : Front F) {D : ℝ}
    (hd : ∀ᶠ N : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 - a N / N →
      ‖series (cut F N) z‖ ≤ exp (D - 5*a N)) : ∀ k, F k = 0 := by
  intro k
  by_contra hk
  have hfpos := norm_pos_iff.mpr hk
  have small : ∀ᶠ N : ℕ in atTop, a N / N ≤ 1/4 :=
    ha.sublinear.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  have large : ∀ᶠ N : ℕ in atTop, D - log ‖F k‖ < a N :=
    ha.grows.eventually (eventually_gt_atTop _)
  obtain ⟨N,hN,hkN,ht,hbig,hD⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop k.natAbs).and (small.and (large.and hd)))).exists
  let j := (k + N).toNat
  have hj : j ≤ 2*N := by omega
  have he : cut F N j = F k := by unfold cut; congr 1; omega
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have htpos := div_pos (ha.pos hN) hn
  have hr : 0 < 1 - a N / N := by linarith
  have hr' : 1 - a N / N < 1 := sub_lt_self _ htpos
  have hc := (hf.cut_slow N).coeff hr hr' hD j
  rw [he] at hc
  have hc' := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le hj)
    hfpos.le).trans hc
  rw [← log_le_iff_le_exp (mul_pos hfpos (pow_pos hr _)),
    log_mul hfpos.ne' (pow_pos hr _).ne', log_pow, Nat.cast_mul, Nat.cast_ofNat] at hc'
  have hi : (1 - a N / N)⁻¹ ≤ 1 + 2 * (a N / N) := by
    rw [inv_le_iff_one_le_mul₀ hr]
    nlinarith
  have hlog : -2 * (a N / N) ≤ log (1 - a N / N) := by
    linarith [one_sub_inv_le_log_of_pos hr]
  linarith only [hbig, hc', mul_le_mul_of_nonneg_left hlog hn.le, div_mul_cancel₀ (a N) hn.ne']

/-- The second product estimate forces every bilateral coefficient to vanish. -/
theorem finish (ha : Regular a) (hf : Front F) (hb : ∀ L, Slow (cut b L))
    (hu : Upper a b) (hl : Lower a b) (hprod : Second a F b) : ∀ k, F k = 0 := by
  obtain ⟨U,hU,hu⟩ := hu
  obtain ⟨B,hB,hl⟩ := hl
  have ht : Tendsto (fun N : ℕ => a N / N) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha.sublinear, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_pos (ha.pos hN) (Nat.cast_pos.mpr hN)
  have small : ∀ᶠ N : ℕ in atTop, a N / N ≤ 1/4 :=
    ha.sublinear.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  have hK : 0 ≤ 1000 + 3*U + 4*B := by positivity
  obtain ⟨D,hd⟩ := hprod ((1000 + 3*U + 4*B) * 32^100 + 5) (by positivity)
  apply extract_late (D := D) ha hf
  filter_upwards [eventually_gt_atTop 0, small, ht.eventually hu, ht.eventually hl, hd]
    with N hN hsmall hupper hlower hbound
  intro z hz
  have htpos := div_pos (ha.pos hN) (Nat.cast_pos.mpr hN : (0:ℝ) < N)
  refine (belt_quotient htpos hsmall hz (hb _) (hf.cut_slow N) hupper hlower hbound).trans
    (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (ha.scale_cap hN) hK]

end IBWS.Interp.Direct
