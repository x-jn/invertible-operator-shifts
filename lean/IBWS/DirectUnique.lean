module

public import IBWS.DirectProducts
public import IBWS.DirectSteps
public import IBWS.DirectCover
public import IBWS.DirectDyadic
public import IBWS.DirectLaurent
public import IBWS.DirectClose
public import IBWS.DirectGrowth
public import IBWS.DirectImprove
public import IBWS.DirectFinal

@[expose] public section

/-! # Direct uniqueness for bilateral convolution

A nonzero second sequence gives lower bounds on the short Laurent
truncations in every direction. At the peak of the logarithmic profile,
division first improves the positive coefficients of F. On returning to
the short truncation, division then forces all coefficients of F to vanish.
No analytic vector is assumed or extracted. -/

noncomputable section
open Real Filter
open scoped Topology
namespace IBWS.Interp.Direct

variable {x a : ℕ → ℝ} {F b : ℤ → ℂ} {C B : ℝ}

theorem lower (ha : Regular a) (hb : Factor a b C) (hu : Upper a b)
    (hc : Closeness b) : Lower a b := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨hs,hd⟩ := steps ha (Factor.cut_slow ha hb) hA hU hc (cost_step a ha A hA)
  have hcost := cover_cost (g := fun t => la b (short t)) (Factor.exists_low ha hb) hs
  exact sharpen ha hA hcost hd

/-- Vanishing of every lag forces the first factor to vanish. The uniform
sum estimate follows from the two weighted square sums in the application. -/
theorem unique (ha : Regular a) (hx : Regular x) (hab : ∀ i, a i ≤ B + x i)
    (hB : 0 ≤ B) (hf : Front F) (hr : Rapid a F) (hb : Factor a b C)
    {D : ℝ} (hD : 0 < D) (hw : WeightedBound (pot x) (pot a) F b D)
    (hz : Vanish F b) : ∀ k, F k = 0 := by
  have hs := Factor.cut_slow ha hb
  have hu := upper ha hb eventually_short short_le_exp (la_split ha hb)
  have hc := closeness hb eventually_short short_double_le short_le_exp (la_split ha hb) narrow_belt
  have hl := lower ha hb hu hc
  have hprod := first ha hx hab hB hD hs hf hw hz
  have hi := improve hf (get_growth ha hf hs hu hl hc hprod)
  exact finish ha hf hs hu hl (second ha hb hs hf hr hi hz)

theorem factor (ha : Regular a) (hC : 0 < C) (hn : ∃ i : ℤ, b i ≠ 0)
    (hc : ∀ i : ℤ, ‖b i‖ / wt (pot a) (-i) ≤ C) : Factor a b |log C| := by
  have h (i : ℤ) : ‖b i‖ ≤ exp (|log C| + pot a (-i)) := by
    have h1 : C ≤ exp |log C| := (log_le_iff_le_exp hC).mp (le_abs_self _)
    rw [exp_add]
    exact ((div_le_iff₀ (show 0 < wt (pot a) (-i) from exp_pos _)).mp
      ((hc _).trans h1))
  refine ⟨abs_nonneg _, hn, fun i => ?_, fun i => ?_⟩
  · simpa [cut, pot, d_profile.zero] using h (i:ℤ)
  · simpa [pot, ha.zero, sub_eq_add_neg, add_assoc] using h (-(i:ℤ))

end IBWS.Interp.Direct
