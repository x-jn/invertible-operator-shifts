module

public import IBWS.CurveWeights
public import IBWS.Rise

@[expose] public section

/-! # Uniform comparison and rapid decay on a separated pair of fibres -/

open Real Filter
namespace IBWS.Interp

variable {x y : Y} {m : ℕ} {F : ℤ → ℂ} {C : ℝ}

theorem reflected (y : Y) (i : ℤ) : (v (amp (digit y)) i)⁻¹ = weights y (-i) := by
  simp only [v, weights, rho, neg_neg, ← exp_neg, neg_sub]

theorem weights_le (h : Rises (digit x) (digit y) m) (i : ℤ) :
    weights y i ≤ exp (2 * exp (2^m)) * weights x i := by
  unfold weights rho
  rw [← exp_add, exp_le_exp]
  let n := (-i).toNat
  by_cases he : 2^m ≤ log n
  · change amp (digit y) n - _ ≤ _ + (amp (digit x) n - _)
    linarith [amp_after h he,exp_pos (2^m)]
  have h0 : 0 ≤ amp (digit x) n := by
    have hp := amp_profile (digit_bounded x)
    simpa only [hp.zero] using hp.mono (Nat.zero_le n)
  have hn : (n : ℝ) ≤ exp (2^m) := le_exp_of_log_le (le_of_not_ge he)
  have hb (j : ℕ) : amp (digit y) j ≤ 2 * j := by
    have hp := amp_profile (digit_bounded y)
    induction j with
    | zero => simp [hp.zero]
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [hp.add j 1, hp.first, ih]
  change amp (digit y) n - _ ≤ _ + (amp (digit x) n - _)
  linarith [hb n]

theorem translated_bound (h : Rises (digit x) (digit y) m) (k : ℤ) :
    ∃ C : ℝ, ∀ i : ℤ, 1 / v (amp (digit y)) i ≤ C * weights x (k-i) := by
  let a := amp (digit x)
  have ha : Profile a := amp_profile (digit_bounded x)
  refine ⟨exp (2 * exp (2^m)) * exp (a k.natAbs + d k.natAbs), ?_⟩
  intro i
  rw [one_div, reflected, mul_assoc]
  apply (weights_le h (-i)).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hratio := rho_ratio ha d_profile k.natAbs (-i)
  have hmul := (div_le_iff₀ (show 0 < rho a d (-i + ↑k.natAbs) from exp_pos _)).mp hratio
  exact hmul.trans (mul_le_mul_of_nonneg_left
    (rho_anti ha d_profile (show k-i ≤ -i + ↑k.natAbs by omega)) (exp_pos _).le)

theorem front_rapid (h : Rises (digit x) (digit y) m) (hC : 0 < C)
    (hf : ∀ i, ‖F i‖ * weights x i ≤ C) : Front F ∧ Rapid (amp (digit y)) F := by
  have he (i : ℤ) : ‖F i‖ ≤ exp (log C - (amp (digit x) (-i).toNat - d i.toNat)) := by
    rw [exp_sub, exp_log hC]
    exact (le_div_iff₀ (exp_pos _)).mpr (hf i)
  refine ⟨⟨log C,fun n => ?_⟩,?_⟩
  · simpa [show amp (digit x) 0 = 0 from (amp_regular (digit_bounded x)).zero]
      using he (n:ℤ)
  intro p hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (amp_rises h p)
  obtain ⟨K,hK⟩ := ((Set.finite_Iio N).image
    (fun j : ℕ => log ‖F (-(j:ℤ))‖ + p * amp (digit y) j)).bddAbove
  refine ⟨max (log C) K,fun n => ?_⟩
  rcases le_or_gt N n with hn | hn
  · have hh : ‖F (-(n:ℤ))‖ ≤ exp (log C - amp (digit x) n) := by
      simpa [d_profile.zero] using he (-(n:ℤ))
    exact hh.trans (exp_le_exp.mpr (sub_le_sub (le_max_left _ _) (hN n hn)))
  · exact le_exp_of_log_le (le_sub_iff_add_le.mpr
      ((hK (Set.mem_image_of_mem _ hn)).trans (le_max_right _ _)))

end IBWS.Interp
