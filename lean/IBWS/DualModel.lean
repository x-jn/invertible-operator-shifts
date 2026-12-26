module

public import IBWS.EVSpec
public import IBWS.Spectrum
public import IBWS.WeightRatio
public import IBWS.DProfile
public import IBWS.Ratio

@[expose] public section

/-! # The reflected scalar shift belongs to the circle-spectrum class

Multiplication by the scalar weight identifies the weighted Hilbert space
with the ordinary square-summable sequences. On that space the inverse
power telescopes to a single ratio. At coordinate −n this ratio is exactly
the exponential of the front rate.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace IBWS.Interp

variable {a : ℕ → ℝ} {w : ℤ → ℝ} {T R : ScalarOp}

private def scalar (r : ℝ) : ℂ →L[ℂ] ℂ := (r : ℂ) • (1 : ℂ →L[ℂ] ℂ)

private theorem scalar_norm {r : ℝ} (hr : 0 ≤ r) : ‖scalar r‖ = r := by
  rw [scalar, norm_smul, Complex.norm_of_nonneg hr, norm_one, mul_one]

private theorem scalar_cancel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    scalar (s/t) ∘L scalar (t/s) = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  change ((s/t : ℝ) : ℂ) * (((t/s : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ ht.ne', div_self hs.ne',
    Complex.ofReal_one, one_mul]

private theorem ratio_power (hw : ∀ i, 0 < w i) (ho : Ordinary w T R)
    (n : ℕ) (x : Scalars) (i : ℤ) :
    (R ^ n) x i = scalar (w i / w (i+n)) (x (i+n)) := by
  change (R ^ n) x i = ((w i / w (i+n) : ℝ) : ℂ) * x (i+n)
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Nat.cast_zero, add_zero, div_self (hw i).ne', Complex.ofReal_one, one_mul]
    rfl
  | succ n ih =>
    rw [pow_succ']
    change R ((R ^ n) x) i = _
    rw [ho.2.1, ih (i+1), ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_div_cancel₀ (hw (i+1)).ne', Nat.cast_succ, show i+1+n = i+(n+1) by omega]

theorem dual_inverse_bounds (hap : Profile a) (ho : Ordinary (v a) T R) (n : ℕ) :
    d n ≤ log ‖R ^ n‖ ∧ log ‖R ^ n‖ ≤ d n + a n := by
  have hw : ∀ i, 0 < v a i := fun _ => exp_pos _
  have hu := norm_reindex_le (R ^ n) (fun i => scalar (v a i / v a (i+n))) n
    (exp (d n + a n)) (exp_pos _).le (fun i => by
      rw [scalar_norm (div_pos (hw _) (hw _)).le]
      exact rho_ratio d_profile hap n i) (ratio_power hw ho n)
  have hl := norm_block_le (R ^ n) (scalar (v a (-n) / v a (-n+n))) (-n+n) (-n)
    (fun x => ratio_power hw ho n x (-n))
  rw [scalar_norm (div_pos (hw _) (hw _)).le] at hl
  have he : exp (d n) ≤ ‖R ^ n‖ := by simpa [v, rho, hap.zero, d_profile.zero] using hl
  have hp := (exp_pos _).trans_le he
  exact ⟨(le_log_iff_exp_le hp).mpr he, (log_le_iff_le_exp hp).mpr hu⟩

private theorem dual_growth (ha : Regular a) (hap : Profile a) (ho : Ordinary (v a) T R) :
    LogGrowth R := by
  refine ⟨1,2,one_pos,two_pos,?_⟩
  filter_upwards [ha.small.eventually_lt_const zero_lt_one,
    d_profile.grows.eventually (eventually_gt_atTop 0)] with n hn hdn
  obtain ⟨hl,hu⟩ := dual_inverse_bounds hap ho n
  have he : a n < d n := (div_lt_one hdn).mp hn
  rw [one_mul, mul_div_assoc]
  exact ⟨hl,hu.trans (by change d n + a n ≤ 2 * d n; linarith)⟩

theorem dual_model (ha : Regular a) (hap : Profile a) :
    ∃ T R : ScalarOp, Ordinary (v a) T R ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} := by
  let A (i : ℤ) := scalar (v a (i+1) / v a i)
  let B (i : ℤ) := scalar (v a i / v a (i+1))
  have hw : ∀ i, 0 < v a i := fun _ => exp_pos _
  have hA (i : ℤ) : ‖A i‖ ≤ 1 := by
    unfold A
    rw [scalar_norm (div_pos (hw _) (hw _)).le]
    exact (rho_edge d_profile hap i).2
  have hB (i : ℤ) : ‖B i‖ ≤ (exp (-2))⁻¹ := by
    unfold B
    rw [scalar_norm (div_pos (hw _) (hw _)).le, ← inv_div]
    exact inv_anti₀ (exp_pos _) (rho_edge d_profile hap i).1
  obtain ⟨T,R,hT,hR,hrt,htr,hn,_⟩ := exists_shift A B 1 (exp (-2))⁻¹
    zero_le_one (by positivity) hA hB (fun i => scalar_cancel (hw i) (hw (i+1)))
    (fun i => scalar_cancel (hw (i+1)) (hw i))
  have ho : Ordinary (v a) T R := ⟨hT,hR,hrt,htr⟩
  exact ⟨T,R,ho,spectrum_shift A T R hT hrt htr hn (dual_growth ha hap ho)⟩

end IBWS.Interp
