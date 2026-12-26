module

public import IBWS.StrongSpec

@[expose] public section

/-! # Spectral window estimates for powers of a positive operator -/

noncomputable section
namespace IBWS

theorem lowWin_continuous (a : ℝ) : Continuous (lowWin a) := by
  unfold lowWin
  fun_prop

theorem highWin_continuous (b : ℝ) : Continuous (highWin b) := by
  unfold highWin
  fun_prop

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Op H} {a b : ℝ}

theorem lowWin_bound (hx : 0 ≤ X) (ha : 0 < a) (m : ℕ) (v : H) :
    ‖(X ^ m) (cfc (lowWin a) X v)‖ ≤ a ^ m * ‖v‖ := by
  have h : ‖X ^ m * cfc (lowWin a) X‖ ≤ a ^ m := by
    rw [← cfc_pow_id (R := ℝ) X m (IsSelfAdjoint.of_nonneg hx),
      ← cfc_mul (· ^ m) (lowWin a) X (by fun_prop) (lowWin_continuous a).continuousOn]
    refine norm_cfc_le (pow_nonneg ha.le _) ?_
    intro t ht
    have ht₀ : 0 ≤ t := spectrum_nonneg_of_nonneg hx ht
    rcases le_total t a with hta | hat
    · have hw : 0 ≤ lowWin a t := le_min zero_le_one (le_max_left _ _)
      have hp := pow_nonneg ht₀ m
      rw [Real.norm_of_nonneg (mul_nonneg hp hw)]
      exact (mul_le_of_le_one_right hp (min_le_left _ _)).trans (pow_le_pow_left₀ ht₀ hta m)
    · have hw : lowWin a t = 0 := by simp [lowWin, max_eq_left (sub_nonpos.mpr hat)]
      rw [hw, mul_zero, norm_zero]
      exact pow_nonneg ha.le _
  exact (X ^ m * cfc (lowWin a) X).le_of_opNorm_le h v

theorem highWin_bound (hx : 0 ≤ X) (hb : 0 < b) (m : ℕ) (v : H) :
    b ^ m * ‖cfc (highWin b) X v‖ ≤ ‖(X ^ m) v‖ := by
  -- Truncating the denominator preserves continuity even at zero.
  let q (t : ℝ) := highWin b t * (b / max b t) ^ m
  have hpos (t : ℝ) : 0 < max b t := hb.trans_le (le_max_left _ _)
  have hq : Continuous q := by
    have hd : Continuous (fun t : ℝ => b / max b t) :=
      continuous_const.div (continuous_const.max continuous_id') (fun t => (hpos t).ne')
    exact (highWin_continuous b).mul (hd.pow m)
  have hq₁ : ‖cfc q X‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one ?_
    intro t _
    have hw : 0 ≤ highWin b t := le_min zero_le_one (le_max_left _ _)
    have hd : 0 ≤ b / max b t := div_nonneg hb.le (hpos t).le
    have hd₁ : b / max b t ≤ 1 := (div_le_one (hpos t)).mpr (le_max_left _ _)
    rw [Real.norm_of_nonneg (show 0 ≤ q t from mul_nonneg hw (pow_nonneg hd m))]
    exact (mul_le_of_le_one_right hw (pow_le_one₀ hd hd₁)).trans (min_le_left _ _)
  have hfac : (b ^ m) • cfc (highWin b) X = cfc q X * X ^ m := by
    rw [← cfc_const_mul _ _ _ (highWin_continuous b).continuousOn,
      ← cfc_pow_id (R := ℝ) X m (IsSelfAdjoint.of_nonneg hx),
      ← cfc_mul q (· ^ m) X hq.continuousOn (by fun_prop)]
    apply cfc_congr
    intro t _
    change b ^ m * highWin b t = highWin b t * (b / max b t) ^ m * t ^ m
    rcases le_total t b with htb | hbt
    · have hw : highWin b t = 0 := by simp [highWin, max_eq_left (sub_nonpos.mpr htb)]
      rw [hw, mul_zero, zero_mul, zero_mul]
    · rw [max_eq_right hbt, mul_assoc, ← mul_pow, div_mul_cancel₀ _ (hb.trans_le hbt).ne',
        mul_comm]
  have h := (cfc q X).le_of_opNorm_le hq₁ ((X ^ m) v)
  change ‖(cfc q X * X ^ m) v‖ ≤ 1 * ‖(X ^ m) v‖ at h
  rw [← hfac, one_mul] at h
  change ‖(b ^ m) • (cfc (highWin b) X v)‖ ≤ ‖(X ^ m) v‖ at h
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hb.le m)] at h
  exact h

end IBWS
