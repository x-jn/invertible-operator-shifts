module

public import IBWS.DirectRadial
public import IBWS.DirectArc

@[expose] public section

/-! # Changing the Laurent truncation at a dyadic step

The old witness lies in the new belt. Replacing the truncation there
costs one unit of deficit before radial and angular propagation. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem transfer_low {f g : ℂ → ℂ} {ζ : ℂ} {t B : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/16) (hu : ‖ζ‖ = 1)
    (hm : B + 2 ≤ margin t)
    (hc : ∀ z, Belt t z → ‖f z - g z‖ ≤ exp (-margin t))
    (hl : Low g (2*t) B ζ) : Low f (2*t) (B+1) ζ := by
  obtain ⟨q, hq, hv⟩ := hl
  have hq' : Belt t q := belt_of_near_rad_double ht ht' hu (by linarith only [hq])
  have he : ‖g q - f q‖ ≤ exp (-(B+1)) := by
    rw [norm_sub_rev]
    exact (hc q hq').trans (exp_le_exp.mpr (by linarith only [hm]))
  have hd : 2 * exp (-(B+1)) ≤ exp (-B) := calc
    _ ≤ exp 1 * exp (-(B+1)) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
    _ = _ := by rw [← exp_add, show 1 + -(B+1) = -B by ring]
  exact ⟨q, hq, by linarith only [he, hd, hv, norm_sub_norm_le (g q) (f q)]⟩

/-- The angular step enlarges a short arc, while the radial step preserves
all directions with a smaller deficit once the whole circle is covered. -/
theorem steps {b : ℤ → ℂ} {a : ℕ → ℝ} {A : ℝ} (ha : Regular a)
    (hs : ∀ L, Slow (cut b L)) (hA : 0 ≤ A)
    (hU : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, Belt t z →
      ‖la b (short t) z‖ ≤ exp (A * scale a t))
    (hc : Closeness b)
    (he : ∀ᶠ t : ℝ in 𝓝[>] 0, cost (2*t) + 2 ≤ margin t ∧
      exp (3 + 1/(10000*t)) * (A * scale a t + 2401*(A * scale a t + cost (2*t) + 1)) ≤
        cost t) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y : ℝ, |x-y| ≤ 1/1000000 →
      Low (la b (short (2*t))) (2*t) (cost (2*t)) (Complex.exp (x*Complex.I)) →
      Low (la b (short t)) t (cost t) (Complex.exp (y*Complex.I))) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, ∀ B : ℝ, 0 ≤ B → B ≤ cost (2*t) →
      Good (la b (short (2*t))) (2*t) B →
      Good (la b (short t)) t (2401*(A*scale a t + B + 1))) := by
  apply eventually_and.mp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16)),
    hU, hc, he] with t ht ht' hbound hclose hcost
  change 0 < t at ht
  change t ≤ 1/16 at ht'
  have hscale : 0 ≤ scale a t := by
    simpa only [ha.zero, Nat.cast_zero, mul_zero, sub_zero] using ha.le_scale ht 0
  have hnonneg := mul_nonneg hA hscale
  have hana (z : ℂ) (hz : Belt t z) : AnalyticAt ℂ (la b (short t)) z := by
    have hz₀ : z ≠ 0 := norm_pos_iff.mp (by linarith only [ht', hz.1])
    have hz₁ : ‖z‖ < 1 := by linarith only [ht, hz.2]
    exact ((hs (short t)).analytic hz₁).div (analyticAt_id.pow _) (pow_ne_zero _ hz₀)
  have hstep (B : ℝ) (hB : 0 ≤ B) (hle : B ≤ cost (2*t)) (ζ : ℂ) (hu : ‖ζ‖ = 1)
      (hl : Low (la b (short (2*t))) (2*t) B ζ) :
      Low (la b (short t)) t (2401*(A*scale a t + B + 1)) ζ := by
    have hm : B + 2 ≤ margin t := (add_le_add_left hle 2).trans hcost.1
    have hnew := transfer_low ht ht' hu hm hclose.1 hl
    rw [add_assoc (A*scale a t) B 1]
    exact radial ht ht' hnonneg (by positivity) hu hana hbound hnew
  constructor
  · intro x y hxy hl
    have hpos : 0 ≤ cost (2*t) := (exp_pos _).le
    have hr := hstep _ hpos le_rfl _ (Complex.norm_exp_ofReal_mul_I x) hl
    obtain ⟨q, hq, hv⟩ := arc ht ht' hnonneg (by positivity) hxy hana hbound hr
    exact ⟨q, hq, (exp_le_exp.mpr (neg_le_neg hcost.2)).trans hv⟩
  · intro B hB hle hgood ζ hu
    exact hstep B hB hle ζ hu (hgood ζ hu)

end IBWS.Interp.Direct
