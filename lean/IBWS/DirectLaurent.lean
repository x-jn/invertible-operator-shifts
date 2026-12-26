module

public import IBWS.DirectSpec

@[expose] public section

/-! # Laurent truncations of the second factor

Each truncation keeps the entire nonnegative part. A fixed nonzero coefficient
therefore gives a lower bound on every sufficiently large truncation, even when
that coefficient has negative index. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {a : ℕ → ℝ} {b : ℤ → ℂ} {C : ℝ}

/-- Translating the indices to the right preserves the exponential majorant. -/
theorem Factor.cut_slow (ha : Regular a) (hb : Factor a b C) (L : ℕ) :
    Slow (cut b L) := by
  apply Major.slow (C := C) _ ha
  intro j
  rcases le_or_gt L j with hj | hj
  · have he : cut b L j = cut b 0 (j-L) := by simp [cut, Int.natCast_sub hj]
    rw [he]
    exact (hb.front (j-L)).trans (exp_le_exp.mpr
      (add_le_add le_rfl (ha.mono (Nat.sub_le j L))))
  · have he : cut b L j = b (-((L-j : ℕ) : ℤ)) := by
      unfold cut
      congr 1
      omega
    have hd : 0 ≤ d (L-j) := d_profile.zero.symm.le.trans (d_profile.mono (Nat.zero_le _))
    have hj' : 0 ≤ a j := ha.zero.symm.le.trans (ha.mono (Nat.zero_le _))
    rw [he]
    exact (hb.back (L-j)).trans (exp_le_exp.mpr
      ((sub_le_self C hd).trans (le_add_of_nonneg_right hj')))

/-- Separating the constant Taylor coefficient adds one negative Laurent term. -/
private theorem la_succ (ha : Regular a) (hb : Factor a b C) (L : ℕ)
    {z : ℂ} (hz : 0 < ‖z‖) (hz' : ‖z‖ < 1) :
    la b (L+1) z = la b L z + b (-((L+1 : ℕ) : ℤ)) / z^(L+1) := by
  have hs := ((hb.cut_slow ha (L+1)).absolute hz').of_norm
  have he : series (cut b (L+1)) z =
      b (-((L+1 : ℕ) : ℤ)) + series (cut b L) z * z := by
    unfold series
    rw [hs.tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun i => ?_
    rw [pow_succ, mul_assoc]
    simp [cut]
  unfold la
  rw [he, add_div, add_comm, pow_succ, mul_div_mul_right _ _ (norm_pos_iff.mp hz)]

theorem la_split (ha : Regular a) (hb : Factor a b C) (L : ℕ)
    {z : ℂ} (hz : 0 < ‖z‖) (hz' : ‖z‖ < 1) :
    la b L z = series (cut b 0) z +
      ∑ m ∈ Finset.range L, b (-((m+1 : ℕ) : ℤ)) / z^(m+1) := by
  induction L with
  | zero => simp [la]
  | succ L ih => rw [la_succ ha hb L hz hz', ih, Finset.sum_range_succ, add_assoc]

/-- Cauchy's estimate on the circle gives a point there with large Laurent
value. Multiplying both sides by the same radial power avoids any loss in L. -/
private theorem low_of_coeff {L : ℕ} (hs : Slow (cut b L)) {j : ℤ} (hL : j.natAbs ≤ L)
    {t B : ℝ} (ht : 0 < t) (ht' : t < 1/2)
    (hB : exp (-B) < ‖b j‖ * (1/2:ℝ)^j.natAbs) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Low (la b L) t B ζ := by
  have hr : 0 < 1-t := by linarith
  have hr' : 1-t < 1 := sub_lt_self _ ht
  by_contra hbad
  have hu : ∀ z : ℂ, ‖z‖ = 1-t → ‖series (cut b L) z‖ ≤ exp (-B) * (1-t)^L := by
    intro z hz
    let ζ := z / ((1-t : ℝ) : ℂ)
    have hζ : ‖ζ‖ = 1 := by
      unfold ζ
      rw [norm_div, Complex.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have he : rad t ζ = z := by
      unfold rad ζ
      exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')
    have hv : ‖la b L z‖ ≤ exp (-B) := by
      apply le_of_not_ge
      intro h
      refine hbad ⟨ζ, hζ, z, ?_, h⟩
      rw [he, sub_self, norm_zero]
      positivity
    rwa [la, norm_div, norm_pow, hz, div_le_iff₀ (pow_pos hr L)] at hv
  let i := (j + (L : ℤ)).toNat
  have hi : i ≤ j.natAbs + L := by omega
  have he : cut b L i = b j := by
    unfold cut
    congr 1
    omega
  have hpow : (1/2:ℝ)^j.natAbs * (1-t)^L ≤ (1-t)^i := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (show 1/2 ≤ 1-t by linarith) j.natAbs) (pow_nonneg hr.le L)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr'.le hi
  have hc := hs.coeff hr hr' hu i
  rw [he] at hc
  apply (mul_lt_mul_of_pos_right hB (pow_pos hr L)).not_ge
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans hc

private theorem exp_inv_growth {D : ℝ} (hD : 0 < D) :
    Tendsto (fun t : ℝ => exp (1/(D*t))) (𝓝[>] 0) atTop := by
  have hi : Tendsto (fun t : ℝ => 1/(D*t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hD)
  exact tendsto_exp_atTop.comp hi

theorem Factor.exists_low (ha : Regular a) (hb : Factor a b C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Low (la b (short t)) t (cost t) ζ := by
  obtain ⟨j, hj⟩ := hb.nz
  have hL : Tendsto short (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (exp_inv_growth (D := 64) (by norm_num))
  have hC : Tendsto cost (𝓝[>] 0) atTop := exp_inv_growth (by norm_num)
  have hsmall : Tendsto (fun t => exp (-cost t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hC)
  have hpos : 0 < ‖b j‖ * (1/2:ℝ)^j.natAbs :=
    mul_pos (norm_pos_iff.mpr hj) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    hL.eventually (eventually_ge_atTop j.natAbs), hsmall.eventually_lt_const hpos]
    with t ht hL' hB
  exact low_of_coeff (hb.cut_slow ha _) hL' ht.1 ht.2 hB

end IBWS.Interp.Direct
