module

public import IBWS.CurvePower
public import IBWS.CurveSeparation
public import IBWS.TorusDimension
public import IBWS.Transitivity
public import IBWS.Positive
public import IBWS.Stability

@[expose] public section

/-! # The original interpolated family

The construction, spectrum, stability and asymptotic constant are
unconditional. Only the final transitivity clause depends on EV58. -/

open MeasureTheory Filter Real
open scoped Topology
namespace IBWS.Interp

def Interpolated : Prop :=
  TopologicalSpace.SeparableSpace (H₂ ν) ∧ ¬ FiniteDimensional ℂ (H₂ ν) ∧
    ∃ (A : ℤ → H₂ ν →L[ℂ] H₂ ν) (T R : V₂ ν →L[ℂ] V₂ ν),
      (∀ i, IsMult (A i) (edge i)) ∧ (∀ i j, A i ∘L A j = A j ∘L A i) ∧
      (∀ i, (A i).IsPositive ∧ (exp (-2) : ℂ) • (1 : H₂ ν →L[ℂ] H₂ ν) ≤ A i ∧ A i ≤ 1) ∧
      Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) ∧
      (∀ (f : V₂ ν) (i : ℤ), T f (i+1) = A i (f i)) ∧
      R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ 1 ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} ∧
      StronglyStable T ∧ StronglyStable (ContinuousLinearMap.adjoint T) ∧
      Tendsto (fun n : ℕ => log ‖R ^ n‖ / d n) atTop (𝓝 1) ∧
      (EV58 → TrivialHyperlat T)

theorem interpolated : Interpolated := by
  have : Nontrivial (H₂ ν) := by
    obtain ⟨f,hf,_⟩ := mult_eigen (IsMult.one (μ := ν)) measurable_const
      (c := 1) (by simp)
    exact ⟨f,0,hf⟩
  obtain ⟨A,B,h⟩ := positiveData (μ := ν) edge (exp (-2)) (exp_pos _)
    edge_measurable edge_bounds
  obtain ⟨T,R,hT,hR,rt,tr,ht,_,_,_⟩ := exists_shift A B 1 (exp (-2))⁻¹
    zero_le_one (by positivity) h.normA h.normB h.ba h.ab
  have hs : Realizes T weights 1 := by
    intro f i
    rw [hT]
    simpa only [one_mul,edge] using h.mult i (f i)
  have hi (f : V₂ ν) (i : ℤ) : ∀ᵐ y ∂ν, (R f i) y =
      ((weights y i / weights y (i+1) : ℝ) : ℂ) * (f (i+1)) y := by
    rw [hR]
    simpa only [edge,inv_div] using h.invMult i (f (i+1))
  have hl : Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [edge_uniform (ε/2) (by positivity)] with i he
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact (h.dist i (1-ε/2) (by linarith) he).trans_lt (by linarith)
  obtain ⟨hst,hco⟩ := stable_pair weights_uniform
    (fun y => rho_anti (amp_profile (digit_bounded y)) d_profile) hs
    (Filter.Eventually.of_forall fun y => rho_limits (amp_profile (digit_bounded y)) d_profile)
  exact ⟨torus_separable,torus_infinite,A,T,R,h.mult,h.comm,h.pos,hl,hT,rt,tr,ht,
    spectrum_shift A T R hT rt tr ht (curve_growth R hi),hst,hco,curve_inverse_asymptotic R hi,
    fun ev => (curve_separates ev hs).trivial⟩

end IBWS.Interp
