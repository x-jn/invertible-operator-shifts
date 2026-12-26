module

public import IBWS.DirectSpec

@[expose] public section

/-! # Moving a lower bound to an exponentially small disk

Dividing by a power of the displacement from the center forces the maximum
modulus on a closed annulus to occur on the inner circle. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem inner_circle {f : ℂ → ℂ} {z q : ℂ} {r R : ℝ} {m : ℕ}
    (hr : 0 < r) (hq : r ≤ ‖q - z‖) (hR : 2 * ‖q - z‖ ≤ R)
    (ha : AnalyticOnNhd ℂ f (closedBall z R))
    (hout : ∀ w : ℂ, ‖w - z‖ = R → ‖f w‖ < ‖f q‖ * 2 ^ m) :
    ∃ w : ℂ, ‖w - z‖ = r ∧ ‖f q‖ * (r / ‖q - z‖) ^ m ≤ ‖f w‖ := by
  let S := closedBall z R ∩ (ball z r)ᶜ
  let g (w : ℂ) := f w / (w - z) ^ m
  have hclosed : IsClosed S := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hbounded : Bornology.IsBounded S := isBounded_closedBall.subset Set.inter_subset_left
  have hqS : q ∈ S := ⟨mem_closedBall_iff_norm.mpr (by linarith only [hr, hq, hR]),
    fun h => hq.not_gt (mem_ball_iff_norm.mp h)⟩
  have hpos (w : ℂ) (hw : w ∈ S) : 0 < ‖w - z‖ :=
    hr.trans_le (le_of_not_gt fun h => hw.2 (mem_ball_iff_norm.mpr h))
  have hg : DifferentiableOn ℂ g S := by
    intro w hw
    have hd : DifferentiableAt ℂ (fun x : ℂ => (x - z) ^ m) w := by fun_prop
    exact ((ha w hw.1).differentiableAt.div hd
      (pow_ne_zero m (norm_pos_iff.mp (hpos w hw)))).differentiableWithinAt
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    hbounded ⟨q, hqS⟩ (hclosed.diffContOnCl_iff.mpr hg)
  have hwS : w ∈ S := hclosed.closure_eq ▸ frontier_subset_closure hw
  have hval : ‖f q‖ * (‖w - z‖ / ‖q - z‖) ^ m ≤ ‖f w‖ := by
    have h : ‖g q‖ ≤ ‖g w‖ := hmax (subset_closure hqS)
    simp only [g, norm_div, norm_pow] at h
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (hpos q hqS) m)]
    exact (div_le_div_iff₀ (pow_pos (hpos q hqS) m) (pow_pos (hpos w hwS) m)).mp h
  rcases frontier_inter_subset (closedBall z R) (ball z r)ᶜ hw with ⟨ho, _⟩ | ⟨_, hi⟩
  · have he := mem_sphere_iff_norm.mp (frontier_closedBall_subset_sphere ho)
    have htwo : 2 ≤ ‖w - z‖ / ‖q - z‖ := (le_div_iff₀ (hpos q hqS)).mpr (hR.trans_eq he.symm)
    exact ((hout w he).not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) htwo m) (norm_nonneg _)).trans hval)).elim
  · rw [frontier_compl] at hi
    have he := mem_sphere_iff_norm.mp (frontier_ball_subset_sphere hi)
    rw [he] at hval
    exact ⟨w, he, hval⟩

/-- A lower bound within radius `t/8` persists within radius `thin t / 2`
with a logarithmic loss bounded by a constant times `(U+B+1)/t`. -/
theorem shrink {f : ℂ → ℂ} {z q : ℂ} {t U B : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/16) (hu : 0 ≤ U) (hb : 0 ≤ B)
    (ha : AnalyticOnNhd ℂ f (closedBall z (t/4)))
    (hU : ∀ w ∈ closedBall z (t/4), ‖f w‖ ≤ exp U)
    (hq : ‖q - z‖ ≤ t/8) (hv : exp (-B) ≤ ‖f q‖) :
    ∃ q' : ℂ, ‖q' - z‖ ≤ thin t / 2 ∧ exp (-(100*(U+B+1)/t)) ≤ ‖f q'‖ := by
  let m := ⌈2 * (U+B+1)⌉₊
  have hm : 2 * (U+B+1) ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) < 2 * (U+B+1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hthin : 0 < thin t := exp_pos _
  have hloss : exp (-(100*(U+B+1)/t)) ≤ ‖f q‖ * thin t ^ m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (pow_nonneg hthin.le m))
    rw [thin, ← exp_natCast_mul, ← exp_add, exp_le_exp]
    field_simp
    linarith only [hm', hu, hb, mul_le_mul_of_nonneg_left ht' hb]
  by_cases h : ‖q - z‖ ≤ thin t / 2
  · have hle : thin t ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by norm_num) ht.le)
    exact ⟨q, h, hloss.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hthin.le hle))⟩
  have hout (w : ℂ) (hw : ‖w - z‖ = t/4) : ‖f w‖ < ‖f q‖ * 2 ^ m := by
    calc
      _ ≤ exp U := hU w (mem_closedBall_iff_norm.mpr hw.le)
      _ < exp (-B + m * log 2) := by
        have hlog : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
        have hmlog := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        exact exp_lt_exp.mpr (by linarith only [hm, hmlog])
      _ = exp (-B) * 2 ^ m := by rw [exp_add, exp_natCast_mul, exp_log (by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)
  have hr : 0 < thin t / 2 := by positivity
  obtain ⟨w, hw, hwval⟩ := inner_circle hr (lt_of_not_ge h).le
    (by linarith only [hq] : 2 * ‖q - z‖ ≤ t/4) ha hout
  have hratio : thin t ≤ (thin t / 2) / ‖q - z‖ := by
    rw [le_div_iff₀ (hr.trans (lt_of_not_ge h))]
    calc
      _ ≤ thin t * (1/2) := mul_le_mul_of_nonneg_left (by linarith only [hq, ht']) hthin.le
      _ = _ := by ring
  exact ⟨w, hw.le, hloss.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hthin.le hratio m) (norm_nonneg _)).trans hwval)⟩

end IBWS.Interp.Direct
