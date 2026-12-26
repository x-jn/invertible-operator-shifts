module

public import IBWS.EVSpec

@[expose] public section

/-! # From a one-sided annihilator to analytic coefficients

The coordinates in the unweighted Hilbert sum must be divided by the
weight. Restricting the resulting convolution to nonnegative indices
does not change its sum, since all the omitted terms vanish. -/

noncomputable section
open Real

namespace IBWS.Interp

variable {a : ℕ → ℝ} {F : ℤ → ℂ}

theorem kills_analytic (ha : a 0 = 0) {b : Scalars} (hb : b ≠ 0) (hk : Kills (v a) F b)
    (hs : ∀ i : ℤ, i < 0 → b i = 0) :
    ∃ h : ℕ → ℂ, (∃ j, h j ≠ 0) ∧ (∃ C, Major a h C) ∧ Annihilates h F := by
  let h (j : ℕ) := b j / (v a j : ℂ)
  have hv (j : ℕ) : v a j = exp (-a j) := by
    simp [v, rho, d]
  refine ⟨h, ?_, ⟨‖b‖ - a 0, ?_⟩, ?_⟩
  · by_contra! hz
    apply hb
    apply lp.ext
    funext i
    rcases lt_or_ge i 0 with hi | hi
    · exact hs i hi
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ℤ) = i := ⟨i.toNat, Int.toNat_of_nonneg hi⟩
    have hp : 0 < v a (j : ℤ) := exp_pos _
    by_contra hbj
    exact div_ne_zero hbj (by exact_mod_cast hp.ne') (hz j)
  · intro j
    unfold h
    rw [norm_div, hv, Complex.norm_of_nonneg (exp_pos _).le, exp_neg,
        div_inv_eq_mul, ha, sub_zero, exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine (lp.norm_apply_le_norm (by norm_num) b j).trans ?_
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  · intro k
    let f (i : ℤ) := F (k-i) * (b i / (v a i : ℂ))
    have hzero (i : ℤ) (hi : i ∉ Set.range ((↑) : ℕ → ℤ)) : f i = 0 := by
      have hneg : i < 0 := lt_of_not_ge fun hle => hi ⟨i.toNat, Int.toNat_of_nonneg hle⟩
      unfold f
      rw [hs i hneg, zero_div, mul_zero]
    have hsum := (Int.ofNat_injective.hasSum_iff hzero).mpr (hk k)
    exact hsum.congr_fun fun j => mul_comm _ _

end IBWS.Interp
