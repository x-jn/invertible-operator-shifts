module

public import IBWS.Dimension
public import IBWS.Shift
public import IBWS.Multiplier
public import IBWS.SpecB
public import IBWS.Variation
public import IBWS.CostBounds

@[expose] public section

/-! # Exact norms of the inverse powers

The symmetric interval bounds the drop over every interval of the given
length. Its full drop is attained on the positive half alone when the
finitely many relevant tests all return the negative sign.
-/

noncomputable section
open MeasureTheory Filter Finset

namespace IBWS

section Powers

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {w : α → ℤ → ℝ}
    {R : V₂ μ →L[ℂ] V₂ μ}

/-- Telescoping of the reciprocal weights on all vectors. -/
theorem inverse_power_apply (hw : ∀ x i, 0 < w x i)
    (hR : ∀ (f : V₂ μ) (i : ℤ), ∀ᵐ x ∂μ, (R f i) x =
      ((w x i / w x (i+1) : ℝ) : ℂ) * (f (i+1)) x)
    (n : ℕ) (f : V₂ μ) (i : ℤ) :
    ∀ᵐ x ∂μ, ((R ^ n) f i) x = ((w x i / w x (i+n) : ℝ) : ℂ) * (f (i+n)) x := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, Nat.cast_zero, add_zero]
    exact .of_forall fun x => by rw [div_self (hw x i).ne', Complex.ofReal_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, ← add_assoc]
    change ∀ᵐ x ∂μ, ((R ^ n) (R f) i) x = _
    filter_upwards [ih (R f), hR f (i+n)] with x hn h1
    rw [hn, h1, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ (hw x _).ne']

/-- The coordinate maps of a power, obtained by compressing to singletons. -/
theorem inverse_power_blocks (hw : ∀ x i, 0 < w x i)
    (hR : ∀ (f : V₂ μ) (i : ℤ), ∀ᵐ x ∂μ, (R f i) x =
      ((w x i / w x (i+1) : ℝ) : ℂ) * (f (i+1)) x)
    (n : ℕ) : ∃ A : ℤ → H₂ μ →L[ℂ] H₂ μ,
      (∀ i, IsMult (A i) (fun x => w x i / w x (i+n))) ∧
      ∀ (f : V₂ μ) i, (R ^ n) f i = A i (f (i+n)) := by
  let A (i : ℤ) : H₂ μ →L[ℂ] H₂ μ :=
    lp.evalCLM ℂ (fun _ : ℤ => H₂ μ) 2 i ∘L (R ^ n) ∘L
      lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H₂ μ) 2 (i+n)
  have hA (i : ℤ) : IsMult (A i) (fun x => w x i / w x (i+n)) := by
    intro v
    let f : V₂ μ := lp.single 2 (i+n) v
    have he : f (i+n) = v := lp.single_apply_self _ _ _
    have h := inverse_power_apply hw hR n f i
    rw [he] at h
    exact h
  refine ⟨A, hA, fun f i => ?_⟩
  apply Lp.ext
  filter_upwards [inverse_power_apply hw hR n f i, hA i (f (i+n))] with x hx hy
  exact hx.trans hy.symm

/-- A uniform estimate on the weight ratios controls the full power. -/
theorem inverse_power_norm_le (hw : ∀ x i, 0 < w x i)
    (hR : ∀ (f : V₂ μ) (i : ℤ), ∀ᵐ x ∂μ, (R f i) x =
      ((w x i / w x (i+1) : ℝ) : ℂ) * (f (i+1)) x)
    (n : ℕ) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x i, w x i / w x (i+n) ≤ M) :
    ‖R ^ n‖ ≤ M := by
  obtain ⟨A, hA, he⟩ := inverse_power_blocks hw hR n
  refine norm_reindex_le (R ^ n) A n M hM (fun i => mult_norm_le (hA i) hM ?_) he
  intro x
  rw [abs_of_pos (div_pos (hw x i) (hw x (i+n)))]
  exact hb x i

end Powers

variable {ε : ℝ}

/-- The extremal ratio is attained on a nonempty open cylinder. -/
private theorem maximal_ratio_event (ε : ℝ) (n : ℕ) :
    0 < μX {x | wB ε x 0 / wB ε x (0+n) =
      Real.exp (2 * ∑ s ∈ range n, costB ε s)} := by
  let U : Set X := ⋂ s ∈ range n, {x | sigma (block edgeB_strict s) x = -1}
  have ho : IsOpen U := by
    apply isOpen_biInter_finset
    intro s _
    exact (isOpen_discrete ({-1} : Set ℤ)).preimage (continuous_sigma _)
  have hn : U.Nonempty := ⟨fun _ => 0, by simp [U, sigma]⟩
  refine (ho.measure_pos μX hn).trans_le (measure_mono ?_)
  intro x hx
  have hs : ∀ s ∈ range n, sigma (block edgeB_strict s) x = -1 := by
    simpa only [U, Set.mem_iInter, Set.mem_ofPred] using hx
  have hz : logB ε x (-(n:ℤ)) = 0 := by
    rw [logB_of_nonpos ε x (by omega), Int.natAbs_neg, Int.natAbs_natCast, radialB]
    exact sum_eq_zero fun s h => by simp [hs s h]
  simp only [Set.mem_ofPred, zero_add, wB, ← Real.exp_sub, ← logB_symmetric ε n x,
    hz, logB_zero]

/-- The exact logarithm of the inverse norm for every length including zero. -/
theorem inverse_log_eq (hε : 0 < ε) (R : Space →L[ℂ] Space)
    (hR : ∀ (f : Space) (i : ℤ), ∀ᵐ x ∂μX, (R f i) x =
      ((wB ε x i / wB ε x (i+1) : ℝ) : ℂ) * (f (i+1)) x)
    (n : ℕ) : Real.log ‖R ^ n‖ = 2 * ∑ s ∈ range n, costB ε s := by
  have hw (x : X) (i : ℤ) : 0 < wB ε x i := Real.exp_pos _
  let S := 2 * ∑ s ∈ range n, costB ε s
  suffices he : ‖R ^ n‖ = Real.exp S by rw [he, Real.log_exp]
  apply le_antisymm
  · apply inverse_power_norm_le hw hR n _ (Real.exp_pos _).le
    intro x i
    rw [wB, wB, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (logB_interval_sharp hε n x i)
  · obtain ⟨A, hA, he⟩ := inverse_power_blocks hw hR n
    have hm (i : ℤ) : Measurable (fun x => wB ε x i) :=
      (Real.continuous_exp.comp (logB_continuous ε i)).measurable
    have h := mult_eigen_le_norm (hA 0) ((hm 0).div (hm (0+n))) (maximal_ratio_event ε n)
    rw [abs_of_pos (Real.exp_pos _)] at h
    exact h.trans (norm_block_le (R ^ n) (A 0) (0+n) 0 (fun f => he f 0))

/-- Explicit growth constants, with no exceptional initial lengths. -/
theorem inverse_growth_all (hε : 0 < ε) (hε1 : ε ≤ 1) (R : Space →L[ℂ] Space)
    (hR : ∀ (f : Space) (i : ℤ), ∀ᵐ x ∂μX, (R f i) x =
      ((wB ε x i / wB ε x (i+1) : ℝ) : ℂ) * (f (i+1)) x)
    (n : ℕ) : ε * n / Real.log (n+2) ≤ Real.log ‖R ^ n‖ ∧
      Real.log ‖R ^ n‖ ≤ 40002 * n / Real.log (n+2) := by
  rw [inverse_log_eq hε R hR]
  obtain ⟨h₁, h₂⟩ := cost_bounds_all hε hε1 n
  constructor
  · calc
      _ = 2 * (ε / 2 * n / Real.log (n+2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

-- Retain the explicit nontriviality argument of the shift interface.
-- The stronger estimates above derive the lower bound on a cylinder directly.
set_option linter.concreteInstances false in
/-- The logarithmic growth estimate for the inverse of the second shift. -/
theorem inverse_growth [Nontrivial Fibre] (hε : 0 < ε) (hε1 : ε ≤ 1)
    (R : Space →L[ℂ] Space)
    (hR : ∀ (f : Space) (i : ℤ), ∀ᵐ x ∂μX, (R f i) x =
      ((wB ε x i / wB ε x (i+1) : ℝ) : ℂ) * (f (i+1)) x) :
    LogGrowth R :=
  ⟨ε, 40002, hε, by norm_num, Eventually.of_forall (inverse_growth_all hε hε1 R hR)⟩

end IBWS
