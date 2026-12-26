module

public import IBWS.DirectSpec

@[expose] public section

/-! # Bounds and comparisons for Laurent truncations

On the belt, the radial factor uses at most a quarter of the coefficient
decay up to the short truncation. On the narrower region we can continue
the estimate up to a peak by controlling the change of slope. -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {a : ℕ → ℝ} {b : ℤ → ℂ} {C t E : ℝ} {z : ℂ}

private theorem small_parameters (C : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1/8 ∧ C ≤ 1/t ∧ 1 ≤ 1/t := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num),
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (max C 1))] with t ht h
  change max C 1 ≤ t⁻¹ at h
  rw [← one_div, max_le_iff] at h
  exact ⟨ht.1, ht.2.le, h⟩

private theorem log_lower {r : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) (hr : 1-4*t ≤ r) :
    -8*t ≤ log r := by
  have hr' : 0 < r := by linarith
  have hi : r⁻¹ ≤ 1 + 8*t := by
    rw [← one_div, div_le_iff₀ hr']
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+8*t by positivity),
      mul_nonneg ht.le (sub_nonneg.mpr ht')]
  linarith only [hi, one_sub_inv_le_log_of_pos hr']

private theorem belt_decay {m : ℕ} (ht : 0 < t) (ht' : t ≤ 1/8) (hz : Belt t z)
    (hm : 32*t*m ≤ d m) : 24*t*m ≤ d m + log ‖z‖ * m := by
  linarith only [hm, mul_le_mul_of_nonneg_right (log_lower ht ht' hz.1) (Nat.cast_nonneg m)]

private theorem peak_decay {K m : ℕ} (ht : 0 < t) (ht' : t ≤ 1/8)
    (hd : 32*t*short t ≤ d (short t)) (hK : Peak t K) (hz : Narrow t z)
    (hm : short t ≤ m) (hm' : m ≤ K) :
    24*t*short t - 1 ≤ d m + log ‖z‖ * m := by
  have hs : slope t ≤ 8*t := by
    unfold slope
    linarith only [log_lower ht ht' (show 1-4*t ≤ 1-t by linarith)]
  have hgap : gap t * m ≤ 1 := by
    calc
      _ ≤ gap t * exp (1/t) := mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr hm').trans hK.small) (exp_pos _).le
      _ ≤ 1 := by
        rw [gap, ← exp_add, exp_le_one_iff, ← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le
  linarith only [hd, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (short t)), hK.left hm hm',
    mul_le_mul_of_nonneg_right (abs_le.mp hz.2).1 (Nat.cast_nonneg m), hgap]

private theorem add_exp_bound {u v : ℝ} (h : u ≤ v) : exp u + exp v ≤ exp (v + 1) := by
  rw [exp_add]
  linarith only [exp_le_exp.mpr h, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos v).le]

variable (ha : Regular a) (hb : Factor a b C)
  (hshort : ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ m : ℕ, m ≤ short t → 32*t*m ≤ d m) ∧
    (∀ m : ℕ, short t ≤ m → d m ≤ 64*t*m) ∧
    8*margin t + 8/t ≤ t*short (2*t))
  (hmono : ∀ {t : ℝ}, 0 < t → short (2*t) ≤ short t)
  (hsize : ∀ {t : ℝ}, 0 < t → (short t : ℝ) ≤ exp (1/t))
  (hsplit : ∀ (L : ℕ) {z : ℂ}, 0 < ‖z‖ → ‖z‖ < 1 →
    la b L z = series (cut b 0) z +
      ∑ m ∈ Finset.range L, b (-((m+1:ℕ):ℤ)) / z^(m+1))

include hb hsplit in
private theorem la_tail {M N : ℕ} (hz : 0 < ‖z‖) (hz' : ‖z‖ < 1) (hmn : M ≤ N)
    (hcount : (N : ℝ) ≤ exp (1/t))
    (hbound : ∀ m : ℕ, M ≤ m → m ≤ N → 1/t + C - E ≤ d m + log ‖z‖ * m) :
    ‖la b N z - la b M z‖ ≤ exp E := by
  have hterm (m : ℕ) (hm : M ≤ m) (hm' : m ≤ N) :
      ‖b (-(m:ℤ)) / z^m‖ ≤ exp (E - 1/t) := by
    rw [norm_div, norm_pow]
    refine (div_le_div_of_nonneg_right (hb.back m) (pow_nonneg hz.le m)).trans ?_
    rw [← exp_log hz, ← exp_natCast_mul, ← exp_sub]
    exact exp_le_exp.mpr (by linarith only [hbound m hm hm'])
  rw [hsplit N hz hz', hsplit M hz hz', add_sub_add_left_eq_sub, ← Finset.sum_Ico_eq_sub _ hmn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.Ico M N, exp (E - 1/t) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp hi
      exact hterm (i+1) (Nat.le_succ_of_le hi) hi'
    _ = ((N-M : ℕ):ℝ) * exp (E - 1/t) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    _ ≤ exp (1/t) * exp (E - 1/t) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le N M)).trans hcount) (exp_pos _).le
    _ = exp E := by rw [← exp_add, add_sub_cancel]

include ha hb hshort hsize hsplit in
theorem upper : Upper a b := by
  refine ⟨208, by norm_num, ?_⟩
  filter_upwards [small_parameters C, hshort] with t ht hd
  obtain ⟨ht, ht', hC, h1⟩ := ht
  intro z hz
  have hunit : ‖z‖ < 1 := by linarith [hz.2]
  have hpos : 0 < ‖z‖ := by linarith [hz.1]
  have hl := ha.scale_lower ht (by linarith)
  have hfront : ‖la b 0 z‖ ≤ exp (C + 200*scale a t) := by
    simpa only [la, pow_zero, div_one] using hb.front.disk ha ht (by linarith) hz.2
  have hback : ‖la b (short t) z - la b 0 z‖ ≤ exp (1/t + C) := by
    apply la_tail hb hsplit hpos hunit (Nat.zero_le _) (hsize ht)
    intro m _ hm
    exact le_trans (by rw [sub_self]; positivity) (belt_decay ht ht' hz (hd.1 m hm))
  calc
    _ ≤ ‖la b (short t) z - la b 0 z‖ + ‖la b 0 z‖ :=
      sub_le_iff_le_add.mp (norm_sub_norm_le _ _)
    _ ≤ exp (1/t + C) + exp (C + 200*scale a t) := add_le_add hback hfront
    _ ≤ exp (C + 200*scale a t + 1) := add_exp_bound (by linarith only [h1, hl])
    _ ≤ _ := exp_le_exp.mpr (by linarith only [hl, h1, hC])

include hb hshort hmono hsize hsplit in
theorem closeness (hnarrow : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, Narrow t z → Belt t z) :
    Closeness b := by
  filter_upwards [small_parameters C, hshort, hnarrow] with t ht hd hn
  obtain ⟨ht, ht', hC, h1⟩ := ht
  have hmargin (m : ℕ) (hm : short (2*t) ≤ m) :
      1/t + C - -margin t ≤ 24*t*m - 1 := by
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) ht.le
    have h := hd.2.2
    rw [show 8/t = 8*(1/t) by ring] at h
    linarith only [hh, hC, h1, h, show 0 < margin t from exp_pos _]
  constructor
  · intro z hz
    have hunit : ‖z‖ < 1 := by linarith [hz.2]
    have hpos : 0 < ‖z‖ := by linarith [hz.1]
    apply la_tail hb hsplit hpos hunit (hmono ht) (hsize ht)
    intro m hm hm'
    exact (hmargin m hm).trans ((sub_le_self _ zero_le_one).trans
      (belt_decay ht ht' hz (hd.1 m hm')))
  · intro K hK z hz
    have hunit : ‖z‖ < 1 := by linarith [(hn z hz).2]
    apply la_tail hb hsplit hz.1 hunit hK.large hK.small
    intro m hm hm'
    exact (hmargin _ (hmono ht)).trans
      (peak_decay ht ht' (hd.1 _ le_rfl) hK hz hm hm')

end IBWS.Interp.Direct
