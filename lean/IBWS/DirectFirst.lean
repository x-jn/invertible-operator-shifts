module

public import IBWS.DirectSpec

@[expose] public section

/-! # The first truncation on the narrow annulus

For a nonnegative coefficient we estimate the omitted terms on the two
tails. For a negative coefficient we estimate the retained terms, whose
indices lie on the increasing side of the tilted profile.
-/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem first_decay {t : ℝ} {z : ℂ} (ht : 0 < t) (ht' : t < 1)
    (hz : Narrow t z) : log ‖z‖ + gap t ≤ -(t/2) := by
  have hs : t ≤ slope t := by
    unfold slope
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr ht')]
  have hg : gap t ≤ t/4 := by
    calc
      gap t = (exp (4/t))⁻¹ := by rw [gap, neg_div, exp_neg]
      _ ≤ (4/t)⁻¹ := inv_anti₀ (by positivity) (by linarith only [add_one_le_exp (4/t)])
      _ = t/4 := inv_div _ _
  linarith only [hs, hg, (abs_le.mp hz.2).2]

private theorem first_gap {t y : ℝ} (ht : 0 < t) (hy : y ≤ exp (2/t)) :
    gap t * y ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left hy (exp_pos (-4/t)).le).trans ?_
  rw [← exp_add, ← add_div, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le

/-- For a long displacement subadditivity gives a better rate than the peak. -/
private theorem first_tail {t : ℝ} {K : ℕ} {z : ℂ} (ht : 0 < t) (hK : Peak t K)
    (hz : Narrow t z) (hdec : log ‖z‖ + gap t ≤ -(t/2)) (m n : ℕ) (hm : K ≤ m) :
    d (m+n) - d m + log ‖z‖ * n ≤ 2 - gap t * n := by
  rcases le_total (n : ℝ) (exp (2/t)) with hn | hn
  · have hp := hK.right hm (Nat.le_add_right m n)
    rw [Nat.cast_add] at hp
    have hzn := mul_le_mul_of_nonneg_right (abs_le.mp hz.2).2 (Nat.cast_nonneg n)
    linarith only [hp, hzn, first_gap ht hn]
  · have hl : 2/t ≤ log ((n : ℝ) + 2) :=
      (le_log_iff_exp_le (by positivity)).mpr (by linarith only [hn])
    have hd : d n ≤ t/2 * n := by
      rw [d, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right
        ((inv_anti₀ (by positivity) hl).trans_eq (inv_div _ _)) (Nat.cast_nonneg n)
    linarith only [d_profile.add m n, hd, mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg n)]

private theorem first_pot {a : ℕ → ℝ} (ha : Regular a) {i : ℤ} (hi : 0 ≤ i) :
    pot a i = -d i.toNat := by
  rw [pot, show (-i).toNat = 0 by omega, ha.zero, zero_sub]

theorem first_piece {a x : ℕ → ℝ} (ha : Regular a) (hx : Regular x)
    {B : ℝ} (hab : ∀ i, a i ≤ B + x i) (hb : 0 ≤ B) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ K : ℕ, Peak t K → ∀ z : ℂ, Narrow t z →
      Piece (pot x) (pot a) 0 K z (B + scale a t + 4) (gap t) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hs : 0 ≤ scale a t := by simpa [ha.zero] using ha.le_scale ht.1 0
  intro K hK z hz j hj
  simp only [Nat.cast_zero, neg_zero, sub_zero]
  rcases le_or_gt 0 j with hj0 | hj0
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg hj0⟩
    have hdec := first_decay ht.1 ht.2 hz
    right
    intro i hi
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    rcases hi with hi | hi
    · rw [pot, pot, show (i - n).toNat = 0 by omega, show i.toNat = 0 by omega,
        show (-(i - n : ℤ)).toNat = (-i).toNat + n by omega, d_profile.zero]
      have hzn := mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg n)
      have htn := mul_nonneg ht.1.le (Nat.cast_nonneg (α := ℝ) n)
      linarith only [ha.add (-i).toNat n, hab (-i).toNat, ha.le_scale ht.1 n, hzn, htn]
    · rw [first_pot ha (by omega), first_pot hx (by omega),
        show i.toNat = (i - n).toNat + n by omega]
      have h := first_tail ht.1 hK hz hdec (i - n).toNat n (by omega)
      linarith only [h, hs, hb]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, -(n : ℤ) = j := ⟨(-j).toNat, by omega⟩
    left
    intro i hi hij
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
      first_pot ha (by omega), first_pot hx hi, show (i - -↑n).toNat = i.toNat + n by omega]
    have hp := hK.left (Nat.le_add_right i.toNat n) (by omega)
    rw [Nat.cast_add] at hp
    have hn : (n : ℝ) ≤ K := by exact_mod_cast (show n ≤ K by omega)
    have he : (n : ℝ) ≤ exp (2/t) := hn.trans (hK.small.trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) ht.1.le)))
    have hzn := mul_le_mul_of_nonneg_right (abs_le.mp hz.2).1 (Nat.cast_nonneg n)
    linarith only [hp, hzn, first_gap ht.1 he, hs, hb]

end IBWS.Interp.Direct
