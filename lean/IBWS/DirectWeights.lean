module

public import IBWS.DirectUnique

@[expose] public section

/-! # Separation for two weighted square sums

Eventual domination gives a bounded additive error on the entire half-line.
This gives rapid decay at every rate on the negative side. The two square
sums control every translate of the absolute convolution by the same bound. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {x a : ℕ → ℝ} {F b : ℤ → ℂ}

private theorem growth_offset {p : ℝ} (hg : ∀ᶠ n : ℕ in atTop, p*a n ≤ x n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, p*a n ≤ B + x n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  obtain ⟨K, hK⟩ := ((Set.finite_Iio N).image (fun n : ℕ => p*a n - x n)).bddAbove
  refine ⟨max 0 K, le_max_left _ _, fun n => sub_le_iff_le_add.mp ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (sub_nonpos.mpr (hN n hn)).trans (le_max_left _ _)
  · exact (hK (Set.mem_image_of_mem _ hn)).trans (le_max_right _ _)

theorem no_pair (hx : Regular x) (ha : Regular a)
    (hg : ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, p*a n ≤ x n)
    (hpair : ConvPair (wt (pot x)) (wt (pot a)) F b) : False := by
  obtain ⟨⟨i, j, hij⟩, hz, C, hC, hf, hb, hw⟩ := hpair
  have he (k : ℤ) : ‖F k‖ ≤ exp (log C - pot x k) := by
    rw [exp_sub, exp_log hC]
    exact (le_div_iff₀ (exp_pos _)).mpr (hf k)
  have hfront : Front F := by
    refine ⟨log C, fun n => ?_⟩
    simpa [pot, hx.zero] using he (n : ℤ)
  have hr : Rapid a F := by
    intro p hp
    obtain ⟨D, _, hD⟩ := growth_offset (hg p hp)
    refine ⟨log C + D, fun n => ?_⟩
    have hn : ‖F (-(n : ℤ))‖ ≤ exp (log C - x n) := by
      simpa [pot, d_profile.zero] using he (-(n : ℤ))
    exact hn.trans (exp_le_exp.mpr (by linarith only [hD n]))
  obtain ⟨B, hB, hax⟩ := growth_offset (hg 1 zero_lt_one)
  have hfactor := factor ha hC ⟨j, fun h => hij (by rw [h, mul_zero])⟩ hb
  have hzero := unique ha hx (by simpa only [one_mul] using hax) hB hfront hr hfactor hC hw hz
  exact hij (by rw [hzero i, zero_mul])

theorem separated (hx : Regular x) (ha : Regular a)
    (hg : ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, p*a n ≤ x n)
    (hf : Summable (fun i : ℤ => (‖F i‖ * wt (pot x) i)^2))
    (hb : Summable (fun i : ℤ => (‖b i‖ / wt (pot a) (-i))^2))
    (hz : Vanish F b) : (∀ i, F i = 0) ∨ (∀ i, b i = 0) := by
  by_contra! h
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := h
  refine no_pair hx ha hg (F := F) (b := b) ⟨⟨j, k, mul_ne_zero hj hk⟩, hz, ?_⟩
  let f := fun i : ℤ => ‖F i‖ * wt (pot x) i
  let g := fun i : ℤ => ‖b i‖ / wt (pot a) (-i)
  let A := ∑' i, f i ^ 2
  let B := ∑' i, g i ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨A + B + 1, by positivity, ?_, ?_, ?_⟩
  · intro i
    change f i ≤ A + B + 1
    have hi : f i ^ 2 ≤ A := hf.le_tsum i fun _ _ => sq_nonneg _
    nlinarith only [sq_nonneg (f i - 1), hi, hA, hB]
  · intro i
    change g i ≤ A + B + 1
    have hi : g i ^ 2 ≤ B := hb.le_tsum i fun _ _ => sq_nonneg _
    nlinarith only [sq_nonneg (g i - 1), hi, hA, hB]
  · intro p
    have hp : HasSum (fun i => g (p-i) ^ 2) B :=
      (Equiv.subLeft p).hasSum_iff.mpr hb.hasSum
    have hs : HasSum (fun i => f i ^ 2 + g (p-i) ^ 2) (A + B) := hf.hasSum.add hp
    have hle (i : ℤ) : f i * g (p-i) ≤ f i ^ 2 + g (p-i) ^ 2 := by
      nlinarith only [sq_nonneg (f i - g (p-i)), sq_nonneg (f i), sq_nonneg (g (p-i))]
    have hn (i : ℤ) : 0 ≤ f i * g (p-i) := by
      unfold f g wt
      positivity
    have hm := Summable.of_nonneg_of_le hn hle hs.summable
    have hu := (hasSum_le hle hm.hasSum hs).trans (le_add_of_nonneg_right zero_le_one)
    simpa only [f, g, neg_sub] using And.intro hm hu

end IBWS.Interp.Direct
