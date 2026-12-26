module

public import IBWS.StrongCFC
public import IBWS.OrderLimit
public import IBWS.Geometric
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section

/-! # Strong convergence of geometric means

On a common spectral interval `[a, b]` with `0 < a`, the logarithm agrees
with the globally continuous function `t ↦ Real.log (max a t)`. This lets
us pass to strong limits before taking Cesàro averages. The operators
need not commute for this limit.
-/

namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Op H} {F : ℕ → Op H} {a b : ℝ}

private theorem log_on_band {Y : Op H} (hy : InBand a b Y) :
    cfc (fun t => Real.log (max a t)) Y = CFC.log Y := by
  unfold CFC.log
  apply cfc_congr
  intro t ht
  exact congrArg Real.log (max_eq_right (hy.2 ht).1)

/-- The common lower bound makes strong convergence pass to logarithms. -/
theorem SOT.log (h : SOT F X) (ha : 0 < a) (hb : ∀ i, InBand a b (F i)) :
    SOT (fun j => CFC.log (F j)) (CFC.log X) := by
  have hx := h.band hb
  have hc : Continuous (fun t : ℝ => Real.log (max a t)) :=
    (continuous_const.max continuous_id).log fun _ => (ha.trans_le (le_max_left _ _)).ne'
  have ht := h.cfc (fun j => IsSelfAdjoint.of_nonneg (hb j).1)
    (IsSelfAdjoint.of_nonneg hx.1) _ hc
  simpa only [log_on_band hx, log_on_band (hb _)] using ht

/-- Vectorwise Cesàro convergence for the mean logarithm. -/
theorem meanLog_limit (ha : 0 < a) (hb : ∀ i, InBand a b (F i)) (h : SOT F X) :
    SOT (meanLog F) (CFC.log X) := by
  intro v
  simpa [meanLog] using (h.log ha hb v).cesaro_smul

/-- A strongly convergent sequence in a common positive band has geometric
means converging to the very same operator. -/
theorem geometric_limit (ha : 0 < a) (hb : ∀ i, InBand a b (F i)) (h : SOT F X) :
    SOT (geometric F) X := by
  have hpos := (h.band hb).strictlyPositive ha
  have ht := (meanLog_limit ha hb h).cfc (meanLog_sa F) IsSelfAdjoint.log Real.exp
    Real.continuous_exp
  change SOT (fun j => NormedSpace.exp (meanLog F j)) X
  simpa only [CFC.real_exp_eq_normedSpace_exp (meanLog_sa F _),
    CFC.real_exp_eq_normedSpace_exp IsSelfAdjoint.log, CFC.exp_log X hpos] using ht

end IBWS
