module

public import IBWS.DirectSpec

@[expose] public section

/-! # The second cut on a belt

For nonnegative convolution indices both omitted tails are small. For negative
indices the retained terms have enough decay from the logarithmic profile to
absorb the radial loss and the change in the weight of the first factor. -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem second_belt_log {t : ℝ} {z : ℂ} (ht : 0 < t) (ht' : t < 1/8)
    (hz : Belt t z) : -8*t ≤ log ‖z‖ ∧ log ‖z‖ ≤ -t/8 := by
  obtain ⟨hl, hu⟩ := hz
  have hhalf : 1/2 ≤ ‖z‖ := by linarith
  have hpos : 0 < ‖z‖ := by linarith
  have hinv : ‖z‖⁻¹ ≤ 1 + 8*t := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith only [hl, mul_le_mul_of_nonneg_left hhalf ht.le]
  constructor
  · linarith only [hinv, one_sub_inv_le_log_of_pos hpos]
  · linarith only [hu, log_le_sub_one_of_pos hpos]

/-- Past the cut, the quotient at the starting index bounds every increment. -/
private theorem second_increment {m k i : ℕ} {t : ℝ} (hm : 0 < m)
    (hi : i ≤ m + k) (hu : d m ≤ 64*t*m) : d i ≤ d m + 64*t*k := by
  have hmr : (0:ℝ) < m := by positivity
  have hl : 0 < log ((m:ℝ)+2) := log_pos (by linarith)
  have hratio : 1 / log ((m:ℝ)+2) ≤ 64*t := by
    apply le_of_mul_le_mul_right _ hmr
    rw [div_mul_eq_mul_div, one_mul]
    exact hu
  refine (d_profile.mono hi).trans ?_
  unfold d
  rw [Nat.cast_add]
  calc
    _ ≤ ((m:ℝ)+k) / log ((m:ℝ)+2) :=
      div_le_div_of_nonneg_left (by positivity) hl
        (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    _ ≤ _ := by
      rw [add_div]
      have h := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg k)
      rw [div_mul_eq_mul_div, one_mul] at h
      exact add_le_add le_rfl h

variable {a : ℕ → ℝ} {p D t : ℝ} {N L : ℕ} {i j : ℤ}

private theorem second_scale_nonneg (ha : Regular a) (ht : 0 < t) : 0 ≤ scale a t := by
  simpa only [ha.zero, Nat.cast_zero, mul_zero, sub_zero] using ha.le_scale ht 0

private theorem second_omitted (ha : Regular a) (hp : 0 < p) (ht : 0 < t)
    (hlarge : p*a N ≤ d L/4) (hshort : ∀ m : ℕ, L ≤ m → d m ≤ 64*t*m)
    (hj : 0 ≤ j) (hi : i < -(N:ℤ) ∨ j - N + L < i) :
    pot a (i - (j-N)) - alt a p i ≤ -p*a N + scale a t + t/32*j := by
  have hjr : (j.toNat:ℝ) = j := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
  rcases hi with hi | hi
  · have h₁ : (-(i - (j-N))).toNat ≤ (-i).toNat + j.toNat := by omega
    have h₂ := (ha.mono h₁).trans (ha.add _ _)
    have h₃ := mul_le_mul_of_nonneg_left (ha.mono (show N ≤ (-i).toNat by omega)) hp.le
    have hs := ha.le_scale ht j.toNat
    rw [hjr] at hs
    rw [pot, alt, show i.toNat = 0 by omega, show (i - (j-N)).toNat = 0 by omega,
      d_profile.zero]
    linarith only [h₂, h₃, hs]
  · let m := (i - (j-N)).toNat
    have hm : L < m := by omega
    have hinc := second_increment (show 0 < m by omega)
      (show i.toNat ≤ m + j.toNat by omega) (hshort m hm.le)
    rw [hjr] at hinc
    have hs := second_scale_nonneg ha ht
    have ha₀ : 0 ≤ a (-i).toNat := ha.zero.symm.le.trans (ha.mono (Nat.zero_le _))
    have hweight : 0 ≤ (p+1)*a (-i).toNat := by positivity
    have hd : 0 ≤ d L := d_profile.zero.symm.le.trans (d_profile.mono (Nat.zero_le _))
    rw [pot, alt, show (-(i - (j-N))).toNat = 0 by omega, ha.zero]
    change 0 - d m - ((p+1)*a (-i).toNat - d i.toNat/2048) ≤ _
    linarith only [hlarge, d_profile.mono hm.le, hd, hinc, hs, hweight]

private theorem second_retained (ha : Regular a) (hp : 0 < p) (ht : 0 < t)
    (hdom : ∀ n, p*a n ≤ D + d n/4)
    (hshort : ∀ m : ℕ, m ≤ L → 32*t*m ≤ d m)
    (hj : j < 0) (hl : -(N:ℤ) ≤ i) (hu : i ≤ j - N + L) :
    pot a (i - (j-N)) - alt a p i ≤ D - p*a N + scale a t + 9*t*j := by
  let m := (i - (j-N)).toNat
  have hN : N ≤ (-i).toNat + m := by omega
  have hmaj := mul_le_mul_of_nonneg_left ((ha.mono hN).trans (ha.add _ _)) hp.le
  have hmi := d_profile.mono (show i.toNat ≤ m by omega)
  have hmj : -(j:ℝ) ≤ m := by exact_mod_cast (show -j ≤ (m:ℤ) by omega)
  have htj := mul_le_mul_of_nonneg_left hmj ht.le
  have htm := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) m)
  have hs := second_scale_nonneg ha ht
  have ha₀ : 0 ≤ a (-i).toNat := ha.zero.symm.le.trans (ha.mono (Nat.zero_le _))
  rw [pot, alt, show (-(i - (j-N))).toNat = 0 by omega, ha.zero]
  change 0 - d m - ((p+1)*a (-i).toNat - d i.toNat/2048) ≤ _
  linarith only [hmaj, hmi, htj, htm, hs, ha₀, hdom m, hshort m (by omega)]

theorem second_piece {a : ℕ → ℝ} (ha : Regular a) {p : ℝ} (hp : 0 < p)
    (hdom : ∃ D : ℝ, ∀ n, p*a n ≤ D + d n/4)
    (hlarge : ∀ᶠ N : ℕ in atTop, p*a N ≤ d (short (a N/N))/4)
    (hshort : ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ m : ℕ, m ≤ short t → 32*t*m ≤ d m) ∧
      (∀ m : ℕ, short t ≤ m → d m ≤ 64*t*m)) :
    ∃ D : ℝ, ∀ᶠ N : ℕ in atTop, let t := a N / N
      ∀ z : ℂ, Belt t z →
        Piece (alt a p) (pot a) N (short t) z (D - p*a N + scale a t) (t/32) := by
  obtain ⟨D, hD⟩ := hdom
  have hD₀ := hD 0
  rw [ha.zero, d_profile.zero, mul_zero, zero_div, add_zero] at hD₀
  have htend : Tendsto (fun N : ℕ => a N / N) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha.sublinear, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_pos (ha.pos hN) (by positivity)
  refine ⟨D, ?_⟩
  filter_upwards [hlarge, htend.eventually hshort, eventually_gt_atTop 0,
    ha.sublinear.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))]
    with N hlargeN hshortN hN hsmall
  intro t
  have ht : 0 < t := div_pos (ha.pos hN) (by positivity)
  intro z hz j _
  obtain ⟨hlo, hhi⟩ := second_belt_log ht hsmall hz
  rcases le_or_gt 0 j with hj | hj
  · right
    intro i hi
    have hj' : (0:ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_nonneg hj']
    have h := second_omitted ha hp ht hlargeN hshortN.2 hj hi
    linarith only [h, hD₀, mul_nonneg ht.le hj', mul_le_mul_of_nonneg_right hhi hj']
  · left
    intro i hl hu
    have hj' : (j:ℝ) ≤ 0 := by exact_mod_cast hj.le
    rw [abs_of_nonpos hj']
    have h := second_retained ha hp ht hD hshortN.1 hj hl hu
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos ht.le hj',
      mul_le_mul_of_nonpos_right hlo hj']

end IBWS.Interp.Direct
