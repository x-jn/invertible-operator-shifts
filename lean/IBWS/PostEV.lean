module

public import IBWS.DiskBound
public import IBWS.TailCut
public import IBWS.Slow
public import IBWS.GoodBase
public import IBWS.RadialStep
public import IBWS.Dyadic
public import IBWS.Joint
public import IBWS.Extraction

@[expose] public section

/-! # Analytic truncation in the presence of zeros

The input is a nonzero analytic annihilator. We bound the quotient using
Poisson–Jensen on an interior disk, without dividing by the annihilator or
assuming anything about its zero set. -/

noncomputable section
open Real Metric
namespace IBWS.Interp

variable {a : ℕ → ℝ} {h b : ℕ → ℂ} {C D K t : ℝ} {z : ℂ}

theorem Slow.nonzero (hs : Slow h) (hn : ∃ j, h j ≠ 0) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ series h z ≠ 0 := by
  by_contra! hz
  obtain ⟨j,hj⟩ := hn
  have hu : ∀ z : ℂ, ‖z‖ = 1/2 → ‖series h z‖ ≤ 0 := by
    intro z he
    rw [hz z (by linarith),norm_zero]
  exact (mul_pos (norm_pos_iff.mpr hj) (pow_pos (by norm_num : (0:ℝ) < 1/2) j)).not_ge
    (hs.coeff (by norm_num) (by norm_num) hu j)

theorem Major.good (hm : Major a h C) (hC : 0 ≤ C) (ha : Regular a)
    (hn : ∃ j, h j ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, 0 < t → t ≤ 1/2 → Good (series h) t (K * scale a t) := by
  have hs := hm.slow ha
  have hh : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (series h) z :=
    fun _ hz => hs.analytic hz
  apply dyadic_good (C := C) ha.scale_lower ha.double (good_base hh (hs.nonzero hn))
  intro t B ht ht' hB hgood
  have ht1 : t ≤ 1 := by linarith
  have hl := scale_quarter (ha.scale_lower ht ht1) ht ht1
  exact good_step ht ht' (by linarith) hB hh (fun _ hz => hm.disk ha ht ht1 hz) hgood

theorem circle_quotient (ha : Regular a) (hm : Major a h C) (hs : Slow b)
    (hprod : Major a (cauchy h b) D)
    (ht : 0 < t) (ht' : t ≤ 1/4) (hg : Good (series h) t (K * scale a t))
    (hz : ‖z‖ = 1-t) :
    ‖series b z‖ ≤ exp (D + 3*C + (800+4*K) * scale a t) := by
  have ht1 : t ≤ 1 := by linarith
  have hr : 0 < 1-t := by linarith
  let ζ := z / ((1-t : ℝ) : ℂ)
  have hu : ‖ζ‖ = 1 := by
    rw [show ζ = _ from rfl, norm_div, Complex.norm_of_nonneg hr.le, hz, div_self hr.ne']
  have he : rad t ζ = z := by
    unfold rad ζ
    exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')
  obtain ⟨q,hq,hb⟩ := hg ζ hu
  rw [he] at hq
  have hsmall (w : ℂ) (hw : w ∈ closedBall z (t/4)) : ‖w‖ ≤ 1-t/8 := by
    linarith [mem_closedBall_iff_norm.mp hw, norm_sub_norm_le w z]
  have hunit (w : ℂ) (hw : w ∈ closedBall z (t/4)) : ‖w‖ < 1 := by
    linarith [hsmall w hw]
  have hh := hm.slow ha
  have hproduct (w : ℂ) (hw : w ∈ closedBall z (t/4)) :
      ‖series h w * series b w‖ ≤ exp (D + 200*scale a t) := by
    rw [hh.mul hs (hunit w hw)]
    exact hprod.disk ha ht ht1 (hsmall w hw)
  refine (disk_division (d := z) (q := q) (by positivity : 0 < t/4)
    (fun w hw => hh.analytic (hunit w hw)) (fun w hw => hs.analytic (hunit w hw))
    (fun w hw => hm.disk ha ht ht1 (hsmall w hw)) (by linarith) hb hproduct).trans_eq ?_
  congr 1
  ring

theorem postEV : PostEV := by
  rintro a F h ha hf hr hn ⟨C,hm⟩ hz
  have hm' : Major a h |C| := fun j =>
    (hm j).trans (exp_le_exp.mpr (add_le_add_left (le_abs_self C) _))
  obtain ⟨K,hK,hgood⟩ := hm'.good (abs_nonneg C) ha hn
  have hK' : 0 ≤ (800+4*K) * (32:ℝ)^100 := by positivity
  apply extract ha hf.cut_slow hK'
  intro p hp
  obtain ⟨D,hd⟩ := tail_cut ha hm' hr hz hp
  refine ⟨D + 3*|C|, ?_⟩
  intro N hN ht z he
  have hpos : 0 < a N / N := div_pos (ha.pos hN) (by positivity)
  refine (circle_quotient ha hm' (hf.cut_slow N) (hd N) hpos ht
    (hgood _ hpos (by linarith)) he).trans (exp_le_exp.mpr ?_)
  have hc := mul_le_mul_of_nonneg_left (ha.scale_cap hN) (show 0 ≤ 800+4*K by positivity)
  linarith only [hc]

end IBWS.Interp
