module

public import IBWS.DirectGeometry
public import IBWS.DirectPeak
public import IBWS.DirectCost
public import IBWS.DirectShrink

@[expose] public section

/-! # Division on a thin disk

At the radius of the peak, the long and short truncations differ by
less than the propagated lower bound. Division by the long truncation
gives a polynomial bound on the logarithm of the other factor. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {a : ℕ → ℝ} {F b : ℤ → ℂ}

private theorem nearby {x y : ℂ} {B M : ℝ}
    (hm : B+2 ≤ M) (hc : ‖x-y‖ ≤ exp (-M))
    (hlo : exp (-B) ≤ ‖y‖) : exp (-(B+1)) ≤ ‖x‖ := by
  have hcost : 2 * exp (-(B+1)) ≤ exp (-B) := by
    rw [show -B = 1 + -(B+1) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le
  have hsmall := hc.trans (exp_le_exp.mpr (show -M ≤ -(B+1) by linarith))
  have hdiff := abs_le.mp ((abs_norm_sub_norm_le x y).trans hsmall)
  linarith only [hcost, hlo, hdiff.1]

private theorem short_to_thin {A B t : ℝ} {z : ℂ}
    (ht : 0 < t) (hu : t ≤ 1/16) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : Slow (cut b (short t))) (hz : ‖z‖ = 1-t)
    (hupper : ∀ w, Belt t w → ‖la b (short t) w‖ ≤ exp A)
    (hlower : Good (la b (short t)) t B) :
    ∃ q : ℂ, ‖q-z‖ ≤ thin t / 2 ∧
      exp (-(100*(A+B+1)/t)) ≤ ‖la b (short t) q‖ := by
  have ht' : 0 < 1-t := by linarith
  let ζ := z / ((1-t : ℝ) : ℂ)
  have hζ : ‖ζ‖ = 1 := by
    rw [show ζ = _ from rfl, norm_div, Complex.norm_of_nonneg ht'.le, hz, div_self ht'.ne']
  have he : rad t ζ = z := by
    unfold rad ζ
    exact mul_div_cancel₀ _ (by exact_mod_cast ht'.ne')
  obtain ⟨q,hq,hval⟩ := hlower ζ hζ
  rw [he] at hq
  have hbelt (w : ℂ) (hw : w ∈ closedBall z (t/4)) : Belt t w := by
    have h := abs_le.mp ((abs_norm_sub_norm_le w z).trans (mem_closedBall_iff_norm.mp hw))
    constructor <;> linarith only [h.1, h.2, hz, ht]
  have han : AnalyticOnNhd ℂ (la b (short t)) (closedBall z (t/4)) := by
    intro w hw
    obtain ⟨h1,h2⟩ := hbelt w hw
    have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (hs.analytic (by linarith : ‖w‖ < 1)).div (analyticAt_id.pow _) (pow_ne_zero _ hn)
  exact shrink ht hu hA hB han (fun w hw => hupper w (hbelt w hw)) hq hval

private theorem peak_division {A B P t : ℝ} {K : ℕ} {z : ℂ}
    (ht : 0 < t) (hu : t ≤ 1/16) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ L, Slow (cut b L)) (hf : Slow (cut F 0))
    (hz : ‖z‖ = 1-t) (hn : ∀ w ∈ closedBall z (thin t), Narrow t w)
    (hc : ∀ w, Narrow t w → Belt t w)
    (hupper : ∀ w, Belt t w → ‖la b (short t) w‖ ≤ exp A)
    (hlower : Good (la b (short t)) t B)
    (hm : 100*(A+B+1)/t + 2 ≤ margin t)
    (hd : ∀ w, Narrow t w → ‖la b K w - la b (short t) w‖ ≤ exp (-margin t))
    (hp : ∀ w, Narrow t w → ‖la b K w * series (cut F 0) w‖ ≤ exp P) :
    ‖series (cut F 0) z‖ ≤ exp (P + 3*(A+1) + 4*(100*(A+B+1)/t + 1)) := by
  obtain ⟨q,hq,hval⟩ := short_to_thin ht hu hA hB (hs _) hz hupper hlower
  have ht0 : 0 < thin t := exp_pos _
  have hq' := hn q (mem_closedBall_iff_norm.mpr (by linarith only [hq,ht0]))
  have hb := nearby hm (hd q hq') hval
  have hu' (w : ℂ) (hw : w ∈ closedBall z (thin t)) : ‖w‖ < 1 := by
    linarith only [ht, (hc w (hn w hw)).2]
  have hk : AnalyticOnNhd ℂ (la b K) (closedBall z (thin t)) := by
    intro w hw
    exact ((hs K).analytic (hu' w hw)).div (analyticAt_id.pow _)
      (pow_ne_zero _ (norm_pos_iff.mp (hn w hw).1))
  have hub (w : ℂ) (hw : w ∈ closedBall z (thin t)) :
      ‖la b K w‖ ≤ exp (A+1) := by
    have he : exp (-margin t) ≤ exp A :=
      exp_le_exp.mpr (by linarith only [hA, show 0 < margin t from exp_pos _])
    have h2 : 2 * exp A ≤ exp (A+1) := by
      rw [add_comm A, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
    linarith only [norm_sub_norm_le (la b K w) (la b (short t) w),
      hupper w (hc w (hn w hw)), hd w (hn w hw), he, h2]
  exact disk_division ht0 hk (fun w hw => hf.analytic (hu' w hw)) hub hq hb
    (fun w hw => hp w (hn w hw))

theorem get_growth (ha : Regular a) (hf : Front F) (hs : ∀ L, Slow (cut b L))
    (hu : Upper a b) (hl : Lower a b) (hc : Closeness b) (hp : First a F b) :
    PolynomialGrowth F := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨B,hB,hL⟩ := hl
  obtain ⟨P,hP,hprod⟩ := hp
  let Q := 100*(A+B+1)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨P+3*A+4*Q+7, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    hU, hL, hc, hprod, peak_exists, thin_narrow, narrow_belt,
    margin_poly Q, scale_polynomial ha] with t ht hu hupper hlower hclose hmul
      hex hn hn' hm hscale
  change 0 < t at ht
  change t ≤ 1/16 at hu
  obtain ⟨K,hK⟩ := hex
  have h1 : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  have hlow := one_le_pow₀ h1 (n := 105)
  have sh : scale a t ≤ (1/t)^110 :=
    hscale.trans (pow_le_pow_right₀ h1 (by decide))
  have sn : 0 ≤ scale a t := by
    simpa only [ha.zero, Nat.cast_zero, mul_zero, sub_zero] using ha.le_scale ht 0
  have loss : 100*(A*scale a t+B*scale a t+1)/t ≤ Q*(1/t)^110 := by
    calc
      _ ≤ 100*(A*(1/t)^105+B*(1/t)^105+(1/t)^105)/t := by
        apply div_le_div_of_nonneg_right _ ht.le
        linarith only [mul_le_mul_of_nonneg_left hscale hA, mul_le_mul_of_nonneg_left hscale hB,
          hlow]
      _ = Q*(1/t)^106 := by
        rw [pow_succ (1/t) 105]
        unfold Q
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) hQ
  intro z hz
  refine (peak_division ht hu (mul_nonneg hA sn) (mul_nonneg hB sn) hs
    (hf.cut_slow 0) hz (hn z hz) hn' hupper hlower (by linarith only [loss,hm])
    (hclose.2 K hK) (hmul K hK)).trans (exp_le_exp.mpr ?_)
  linarith only [loss, mul_le_mul_of_nonneg_left sh hP,
    mul_le_mul_of_nonneg_left sh hA, one_le_pow₀ h1 (n := 110)]

end IBWS.Interp.Direct
