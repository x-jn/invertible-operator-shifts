module

public import IBWS.Regular
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A discrete scale for the analytic estimates

The supremum of the tilted sequence controls the whole power series. Dilating
the index by a fixed integer also gives a fast increase as the tilt is halved.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace IBWS.Interp
variable {a : ℕ → ℝ} {t : ℝ}

theorem Regular.le_scale (ha : Regular a) (ht : 0 < t) (j : ℕ) :
    a j - t/32 * j ≤ scale a t := by
  apply le_csSup _ (Set.mem_range_self j)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ha.sublinear.eventually (gt_mem_nhds (by positivity : 0 < t/32)))
  refine ⟨a N, ?_⟩
  rintro _ ⟨i, rfl⟩
  rcases le_or_gt i N with h | h
  · exact (sub_le_self _ (by positivity)).trans (ha.mono h)
  have hi : 0 < (i : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h
  exact (sub_nonpos.mpr ((div_lt_iff₀ hi).mp (hN i h.le)).le).trans
    (ha.zero.symm.le.trans (ha.mono (Nat.zero_le N)))

theorem Regular.scale_lower (ha : Regular a) (ht : 0 < t) (ht' : t ≤ 1) :
    1/t ≤ 4 * scale a t := by
  let m := ⌈1/t⌉₊
  have hm : 1/t ≤ m := Nat.le_ceil _
  have hu : (m : ℝ) ≤ 2/t := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/t)).le.trans ?_
    rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    linarith
  have hsq := mul_le_mul_of_nonneg_right ((le_div_iff₀ ht).mp hu) (Nat.cast_nonneg (α := ℝ) m)
  have hl := ha.sqrt (m ^ 2)
  have h := ha.le_scale ht (m ^ 2)
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at hl
  rw [Nat.cast_pow] at h
  linarith only [h, hl, hsq, hm, show (0:ℝ) ≤ m by positivity]

private theorem dyadic_growth (ha : Regular a) (j : ℕ) :
    131072 * a j ≤ a (2^18 * j) := by
  rcases j.eq_zero_or_pos with hj | hj
  · simp [hj, ha.zero]
  have h := ha.lower hj (Nat.le_mul_of_pos_left j (by positivity : 0 < 2^18))
  have hj' : (j : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hj'] at h
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left ?_ (ha.pos hj).le).trans h
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = (2:ℝ) ^ ((17:ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem Regular.double (ha : Regular a) (ht : 0 < t) :
    131072 * scale a (2*t) ≤ scale a t := by
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 131072)]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j, rfl⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 131072)]
  have h := ha.le_scale ht (2^18*j)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  change (a j - 2*t/32*j) * 131072 ≤ scale a t
  rw [sub_mul, mul_comm (a j)]
  refine (sub_le_sub (dyadic_growth ha j) ?_).trans h
  exact le_of_eq (by ring)

private theorem cap_node (ha : Regular a) {N : ℕ} (hN : 0 < N) :
    a (32^100 * N) ≤ a N * (32:ℝ)^99 := by
  have h := ha.upper hN (Nat.le_mul_of_pos_left N (by positivity : 0 < 32^100))
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hN',
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 32),
    show ((100:ℕ) : ℝ) * 0.99 = ((99:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

theorem Regular.scale_cap (ha : Regular a) {N : ℕ} (hN : 0 < N) :
    scale a (a N / N) ≤ (32:ℝ)^100 * a N := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨m, rfl⟩
  have hpos := ha.pos hN
  have h := cap_node ha hN
  rcases le_or_gt m (32^100 * N) with hm | hm
  · refine (sub_le_self _ (by positivity)).trans ((ha.mono hm).trans (h.trans ?_))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) hpos.le
  have hm' : 0 < (m:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm
  have hn' : 0 < (N:ℝ) := by positivity
  have hb : a m / m ≤ a N / N / 32 := by
    calc
      _ ≤ a (32^100 * N) / ((32^100 * N : ℕ) : ℝ) := ha.ratio (by positivity) hm.le
      _ ≤ a N * (32:ℝ)^99 / ((32^100 * N : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ (32 : ℝ) 99]
        field_simp
  exact (sub_nonpos.mpr ((div_le_iff₀ hm').mp hb)).trans (by positivity)

end IBWS.Interp
