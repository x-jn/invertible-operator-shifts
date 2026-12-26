module

public import IBWS.Common
public import IBWS.Cut
public import IBWS.Polynomial
public import IBWS.Truncate

@[expose] public section

/-! # Scalar uniqueness for the two-point construction

At a crossing the stronger of the retained and omitted estimates beats the
loss from both Mahler-measure coefficient estimates. We choose one crossing
large enough for the two distinguished indices and the fixed convolution
budget. No normalization of the two input sequences is needed.
-/

namespace IBWS

private theorem ratioA {a b : ℤ} {M : ℕ} (h : 8 * (a - b) ≤ -(6 * (M : ℤ))) :
    (256 : ℝ) ^ a / 256 ^ b ≤ ((2 : ℝ) ^ (6*M))⁻¹ := by
  rw [← zpow_sub₀ (by norm_num : (256 : ℝ) ≠ 0),
    show (256 : ℝ) = (2 : ℝ) ^ (8 : ℤ) by norm_num, ← zpow_mul]
  refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h) ?_
  rw [zpow_neg, ← show ((6*M : ℕ) : ℤ) = 6 * (M : ℤ) by omega, zpow_natCast]

/-- Every coefficient of the product of the two cuts is exponentially small. -/
theorem cutPoly_boundA {h g : ℤ → ℤ} (hx : ∀ a b, h a - h b ≤ |a-b|)
    (hy : ∀ a b, g a - g b ≤ |a-b|) {L M : ℕ} (hLM : 16*L ≤ M)
    (hin : ∀ i : ℤ, |i| ≤ (M : ℤ) → |i| - 2 * (L : ℤ) ≤ h i)
    (hjn : ∀ i : ℤ, |i| ≤ (M : ℤ) → g i ≤ 2 * (L : ℤ) - |i|)
    (hout : ∀ i : ℤ, (M : ℤ) ≤ |i| → 2*(M : ℤ) - 4*(L : ℤ) ≤ h i - g i)
    {F b : ℤ → ℂ} {C : ℝ}
    (hz : ∀ p : ℤ, HasSum (fun i : ℤ => F i * b (p-i)) 0)
    (hs : ∀ p : ℤ, Summable (fun i =>
      ‖F i‖ * (256 : ℝ) ^ h i * (‖b (p-i)‖ / (256 : ℝ) ^ g (i-p))) ∧
      (∑' i, ‖F i‖ * (256 : ℝ) ^ h i * (‖b (p-i)‖ / (256 : ℝ) ^ g (i-p))) ≤ C)
    (k : ℕ) :
    ‖(cutPoly F M * cutPoly b M).coeff k‖ ≤ C * ((2 : ℝ) ^ (6*M))⁻¹ := by
  rw [cutPoly_mul_coeff]
  let p := (k : ℤ) - 2*M
  refine cut_ratio_le (w := fun i => (256 : ℝ) ^ h i) (v := fun i => (256 : ℝ) ^ g i)
    M p (fun _ => by positivity) (fun _ => by positivity) (hz p) (hs p) (by positivity) ?_
  rcases either_exponent L M p (by omega) with hr | ho
  · left
    intro i hi hl
    have hh := retained_gap hin hjn hi hl
    rw [show i + (p-i) = p by omega, show -(p-i) = i-p by omega] at hh
    exact ratioA (by omega)
  · right
    intro i hi
    have hh := omitted_gap hx hy hout hi
    rw [show i + (p-i) = p by omega, show -(p-i) = i-p by omega] at hh
    exact ratioA (by omega)

private theorem four_mul_add_one_le {M : ℕ} (hm : 2 ≤ M) : 4*M+1 ≤ 4^M := by
  induction M, hm using Nat.le_induction with
  | base => decide
  | succ M hm ih => rw [pow_succ]; omega

private theorem budgetA {d M : ℕ} (hd : d ≤ 4*M) (hm : 2 ≤ M) {C : ℝ} (hC : 0 < C) :
    (2 : ℝ) ^ (4*M) * (Real.sqrt ((d : ℝ) + 1) * (C * ((2 : ℝ) ^ (6*M))⁻¹)) ≤
      C / 2^M := by
  have hs : Real.sqrt ((d : ℝ) + 1) ≤ 2^M := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← pow_mul, Nat.mul_comm M 2, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    exact_mod_cast (Nat.add_le_add_right hd 1).trans (four_mul_add_one_le hm)
  calc
    _ ≤ (2 : ℝ) ^ (4*M) * (2^M * (C * ((2 : ℝ) ^ (6*M))⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
    _ = C / 2^M := by
      rw [pow_mul', pow_mul']
      field_simp

/-- A pair of nonzero sequences with vanishing convolution cannot occur
for the two-point crossing weights. -/
theorem uniqueA (h g : ℤ → ℤ) (hx : ∀ a b, h a - h b ≤ |a-b|)
    (hy : ∀ a b, g a - g b ≤ |a-b|) (hc : CrossingA h g) (F b : ℤ → ℂ)
    (hf : ConvPair (fun i => (256 : ℝ)^h i) (fun i => (256 : ℝ)^g i) F b) : False := by
  obtain ⟨a, d, had⟩ := hf.nonzero
  obtain ⟨C, hC, _, _, hs⟩ := hf.bound
  have hpos := norm_pos_iff.mpr had
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ‖F a * b d‖)
  obtain ⟨L, M, hM, hLM, hin, hjn, hout⟩ := hc (N + a.natAbs + d.natAbs + 2)
  have hP := cutPoly_degree F M
  have hQ := cutPoly_degree b M
  have hdeg : (cutPoly F M * cutPoly b M).natDegree ≤ 4*M :=
    Polynomial.natDegree_mul_le.trans (by omega)
  have hpair := coeff_pair_sup _ _ (a + M).toNat (d + M).toNat M _ hP hQ
    (cutPoly_boundA hx hy hLM hin hjn hout hf.zero hs)
  rw [cutPoly_coeff F M a (by rw [abs_le]; omega),
    cutPoly_coeff b M d (by rw [abs_le]; omega)] at hpair
  have hlt : C / (2 : ℝ)^M < ‖F a * b d‖ := by
    have hNM : N ≤ 2^M := le_trans (by omega : N ≤ M) Nat.lt_two_pow_self.le
    have hgt := (div_lt_iff₀ hpos).mp (hN.trans_le (by exact_mod_cast hNM : (N : ℝ) ≤ 2^M))
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact hgt
  exact hlt.not_ge (hpair.trans (budgetA hdeg (by omega) hC))

end IBWS
