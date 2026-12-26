module

public import IBWS.DirectSpec

@[expose] public section

/-! # Improving the uniform lower bound by dyadic induction -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

/-- The cost bound starts the induction on a fixed interval. At each smaller
radius parameter we use the better of the two bounds to meet the step's cap. -/
theorem sharpen {a : ℕ → ℝ} {b : ℤ → ℂ} {A : ℝ} (ha : Regular a) (hA : 0 ≤ A)
    (hcost : ∀ᶠ t : ℝ in 𝓝[>] 0, Good (la b (short t)) t (cost t))
    (step : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ B : ℝ, 0 ≤ B → B ≤ cost (2*t) →
      Good (la b (short (2*t))) (2*t) B →
      Good (la b (short t)) t (2401*(A*scale a t + B + 1))) : Lower a b := by
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht using ht.2.le
  obtain ⟨r, hr, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (small.and (hcost.and step))
  have hs {t : ℝ} (ht : t ∈ Set.Ioo 0 r) : 1/4 ≤ scale a t :=
    scale_quarter (ha.scale_lower ht.1 (h ht).1) ht.1 (h ht).1
  let K := max (4*cost (r/2)) (4802*(A+4))
  have hK₁ : 4*cost (r/2) ≤ K := le_max_left _ _
  have hK₂ : 4802*(A+4) ≤ K := le_max_right _ _
  have hK : 0 ≤ K := by linarith only [hK₂, hA]
  have base {t : ℝ} (ht : t ∈ Set.Ioo 0 r) (ht' : r/2 ≤ t) :
      Good (la b (short t)) t (K * scale a t) := by
    refine (h ht).2.1.mono ?_
    have hc : cost t ≤ cost (r/2) :=
      exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity) (by linarith only [ht']))
    linarith only [hc, hK₁, mul_le_mul_of_nonneg_left (hs ht) hK]
  refine ⟨K, hK, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r/2/t) (show (1 : ℝ) < 2 by norm_num)
  have hint := (div_lt_iff₀ ht.1).mp hn
  clear hn
  induction n generalizing t with
  | zero =>
    rw [pow_zero, one_mul] at hint
    exact base ht hint.le
  | succ n ih =>
    by_cases hbase : r/2 ≤ t
    · exact base ht hbase
    have h2t : 2*t ∈ Set.Ioo 0 r := ⟨by linarith only [ht.1], by linarith only [hbase]⟩
    rw [pow_succ, mul_assoc] at hint
    let B := min (cost (2*t)) (K * scale a (2*t))
    have hg : Good (la b (short (2*t))) (2*t) B := by
      unfold B
      rcases le_total (cost (2*t)) (K * scale a (2*t)) with hle | hle
      · rw [min_eq_left hle]
        exact (h h2t).2.1
      · rw [min_eq_right hle]
        exact ih _ h2t hint
    have hks := mul_nonneg hK (show 0 ≤ scale a (2*t) by linarith only [hs h2t])
    have hB : 0 ≤ B := le_min (exp_pos _).le hks
    refine ((h ht).2.2 B hB (min_le_left _ _) hg).mono ?_
    -- Half of the target bound absorbs the fresh cost and half carries the previous bound.
    have hprev : B ≤ K * scale a (2*t) := min_le_right _ _
    have hnew := mul_le_mul_of_nonneg_right hK₂ (show 0 ≤ scale a t by linarith only [hs ht])
    have hd := mul_le_mul_of_nonneg_left (ha.double ht.1) hK
    linarith only [hs ht, hnew, hd, hprev, hks]

end IBWS.Interp.Direct
