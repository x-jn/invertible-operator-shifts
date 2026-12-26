module

public import IBWS.StrongSpec

@[expose] public section

/-! # Strong limits and spectral bounds -/

noncomputable section
open Filter
open scoped Topology

namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Op H} {F : ℕ → Op H} {a b : ℝ}

/-- Both symmetry and the sign of the quadratic form pass to a strong limit. -/
theorem SOT.nonneg (h : SOT F X) (hp : ∀ i, 0 ≤ F i) : 0 ≤ X := by
  have hpos (i : ℕ) := ContinuousLinearMap.nonneg_iff_isPositive.mp (hp i)
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨?_, ?_⟩
  · intro u v
    exact tendsto_nhds_unique_of_eventuallyEq
      ((h u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)))
      ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (h v))
      (Eventually.of_forall fun i => (hpos i).inner_left_eq_inner_right u v)
  · intro u
    have hq := (h u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hq)
      (Eventually.of_forall fun i => (hpos i).re_inner_nonneg_left u)

/-- Use the order interval between two scalar operators to keep both spectral bounds. -/
theorem SOT.band [CompleteSpace H] (h : SOT F X) (hp : ∀ i, InBand a b (F i)) :
    InBand a b X := by
  have hx := h.nonneg (fun i => (hp i).1)
  have hl : SOT (fun i => F i - algebraMap ℝ (Op H) a) (X - algebraMap ℝ (Op H) a) :=
    fun v => (h v).sub tendsto_const_nhds
  have hu : SOT (fun i => algebraMap ℝ (Op H) b - F i) (algebraMap ℝ (Op H) b - X) :=
    fun v => tendsto_const_nhds.sub (h v)
  have ha : algebraMap ℝ (Op H) a ≤ X := by
    refine sub_nonneg.mp (hl.nonneg fun i => sub_nonneg.mpr ?_)
    exact (algebraMap_le_iff_le_spectrum (r := a) (hp i).1.isSelfAdjoint).mpr
      fun x he => ((hp i).2 he).1
  have hb : X ≤ algebraMap ℝ (Op H) b := by
    refine sub_nonneg.mp (hu.nonneg fun i => sub_nonneg.mpr ?_)
    exact (le_algebraMap_iff_spectrum_le (r := b) (hp i).1.isSelfAdjoint).mpr
      fun x he => ((hp i).2 he).2
  exact ⟨hx, fun x he =>
    ⟨(algebraMap_le_iff_le_spectrum hx.isSelfAdjoint).mp ha x he,
     (le_algebraMap_iff_spectrum_le hx.isSelfAdjoint).mp hb x he⟩⟩

theorem band_of_complex (hp : X.IsPositive)
    (hs : spectrum ℂ X ⊆ Complex.ofReal '' Set.Icc a b) : InBand a b X := by
  refine ⟨hp.nonneg, fun x hx => ?_⟩
  have hxs : (x : ℂ) ∈ spectrum ℂ X := spectrum.algebraMap_mem ℂ hx
  obtain ⟨y, hy, he⟩ := hs hxs
  exact Complex.ofReal_injective he ▸ hy

end IBWS
