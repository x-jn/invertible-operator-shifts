module

public import IBWS.FibreSpec
public import IBWS.Positive
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Decay of the off-diagonal compressions

At the end of a midpoint block, the large height on the upper half of the
alphabet controls the inverse product there. On the lower half the small
height controls the forward product. Conjugating in between gives a bound
uniform over operators with the same bound on their conjugates.
-/

noncomputable section
open Filter Topology
namespace IBWS

variable {W V : ℤ → FibreOp} {E : ℕ → FibreOp}

private theorem mid_inverse_bound (h : ProductsA W V) (hE : MidFamily E) (k : ℕ) :
    ‖E k ∘L V (edgeA (midIndex k + 1))‖ ≤
      (256 : ℝ) ^ (2 * (edgeA (midIndex k) : ℤ)) := by
  apply mult_norm_le (mult_comp (hE k) (h.mulV _)) (by positivity)
  intro x
  by_cases hx : 2^k ≤ (x k).val
  · have hs : sigma (midIndex k) x = 1 := by rw [sigma_midIndex, ite_eq_left hx]
    have hb := hA_lower hs (edgeA (midIndex k + 1)) (by simp)
    rw [abs_of_nonneg (by positivity)] at hb
    rw [mid, ite_eq_left hx, one_mul, diagonalA, ← zpow_neg, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [mid, ite_eq_right hx, zero_mul, abs_zero]
    positivity

private theorem mid_forward_bound (h : ProductsA W V) (hE : MidFamily E) (k : ℕ) :
    ‖W (edgeA (midIndex k + 1)) ∘L (1 - E k)‖ ≤
      (256 : ℝ) ^ (2 * (edgeA (midIndex k) : ℤ) - 2 * edgeA (midIndex k + 1)) := by
  apply mult_norm_le (mult_comp (h.mulW _) (IsMult.one.sub (hE k))) (by positivity)
  intro x
  by_cases hx : 2^k ≤ (x k).val
  · rw [mid, ite_eq_left hx, sub_self, mul_zero, abs_zero]
    positivity
  · have hs : sigma (midIndex k) x = -1 := by rw [sigma_midIndex, ite_eq_right hx]
    have hb := hA_upper hs (edgeA (midIndex k + 1)) (by simp)
    rw [abs_of_nonneg (by positivity)] at hb
    rw [mid, ite_eq_right hx, sub_zero, mul_one, diagonalA, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem triple_bound {A B C : FibreOp} {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) :
    ‖A ∘L B ∘L C‖ ≤ a * (b * c) :=
  (A.opNorm_comp_le _).trans (mul_le_mul ha
    ((B.opNorm_comp_le _).trans (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb)))
    (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- The quantitative compression estimate at a midpoint threshold. -/
theorem compression_bound (h : ProductsA W V) (hE : MidFamily E) {D : FibreOp} {K : ℝ}
    (hd : ∀ i : ℤ, ‖W i ∘L D ∘L V i‖ ≤ K) (k : ℕ) :
    ‖E k ∘L D ∘L (1 - E k)‖ ≤
      K * (256 : ℝ) ^ (-2 * (edgeA (midIndex k + 1) : ℤ) + 4 * edgeA (midIndex k)) := by
  let M : ℤ := edgeA (midIndex k + 1)
  let L : ℤ := edgeA (midIndex k)
  have hfix (v : Fibre) : V M (W M v) = v := DFunLike.congr_fun (h.vw M) v
  have heq : E k ∘L D ∘L (1 - E k) =
      (E k ∘L V M) ∘L (W M ∘L D ∘L V M) ∘L (W M ∘L (1 - E k)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, hfix]
  rw [heq]
  calc
    _ ≤ (256 : ℝ) ^ (2 * L) * (K * (256 : ℝ) ^ (2 * L - 2 * M)) :=
      triple_bound (mid_inverse_bound h hE k) (hd M) (mid_forward_bound h hE k)
    _ = K * (256 : ℝ) ^ (-2 * M + 4 * L) := by
      rw [mul_left_comm, ← zpow_add₀ (by norm_num : (256 : ℝ) ≠ 0),
        show 2 * L + (2 * L - 2 * M) = -2 * M + 4 * L by omega]

theorem compression_limit (h : ProductsA W V) (hE : MidFamily E) {D : FibreOp}
    (hd : D ∈ FibreAlgebra W V) :
    Tendsto (fun k => ‖E k ∘L D ∘L (1 - E k)‖) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hd
  have hK0 := (norm_nonneg _).trans (hK 0)
  have ht : Tendsto (fun k => K * ((256 : ℝ)⁻¹) ^ midIndex k) atTop (𝓝 0) := by
    have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (256 : ℝ)⁻¹) (by norm_num)
    simpa using (ht'.comp tendsto_midIndex).const_mul K
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
  refine (compression_bound h hE hK k).trans (mul_le_mul_of_nonneg_left ?_ hK0)
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  have hL : midIndex k ≤ edgeA (midIndex k) := edgeA_strict.id_le _
  have hM := edgeA_growth (midIndex k)
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

end IBWS
