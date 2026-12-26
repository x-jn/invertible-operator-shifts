module

public import IBWS.ModelB
public import IBWS.InversePowers
public import IBWS.Spectrum

@[expose] public section

/-! # Weights converging to the identity -/

open MeasureTheory
namespace IBWS

variable {ε : ℝ} {A B : ℤ → Fibre →L[ℂ] Fibre} {T R U : Space →L[ℂ] Space}

theorem SystemB.reverse_action (h : SystemB ε A B T R U) (f : Space) (i : ℤ) :
    ∀ᵐ x ∂μX, (R f i) x =
      ((wB ε x i / wB ε x (i+1) : ℝ) : ℂ) * (f (i+1)) x := by
  rw [h.left]
  simpa only [aB,inv_div] using h.invMult i (f (i+1))

/-- There is an exact inverse norm formula at every length. -/
theorem SystemB.log_eq (h : SystemB ε A B T R U) (hε : 0 < ε) (n : ℕ) :
    Real.log ‖R ^ n‖ = 2 * ∑ s ∈ Finset.range n, costB ε s :=
  inverse_log_eq hε R h.reverse_action n

theorem SystemB.bounds (h : SystemB ε A B T R U) (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ε * n / Real.log (n+2) ≤ Real.log ‖R ^ n‖ ∧
    Real.log ‖R ^ n‖ ≤ 40002 * n / Real.log (n+2) :=
  inverse_growth_all hε hε1 R h.reverse_action n

theorem SystemB.growth (h : SystemB ε A B T R U) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    LogGrowth R :=
  ⟨ε,40002,hε,by norm_num,Filter.Eventually.of_forall (h.bounds hε hε1)⟩

theorem SystemB.circle (h : SystemB ε A B T R U) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    spectrum ℂ T = {z : ℂ | ‖z‖ = 1} := by
  have : Nontrivial Fibre := fibre_nontrivial
  exact spectrum_shift A T R h.right h.rt h.tr h.contractive (h.growth hε hε1)

theorem witnessB (hε : 0 < ε) (hε1 : ε ≤ 1) : NearIdExample ε Fibre := by
  obtain ⟨P,Q,S,V,W,h⟩ := modelB hε hε1
  exact ⟨P,S,V,W,h.comm,h.pos,h.limit,h.right,h.rt,h.tr,h.contractive,h.unit,h.close,
    h.sep.trivial,h.circle hε hε1,h.stable,h.costable,h.growth hε hε1⟩

end IBWS
