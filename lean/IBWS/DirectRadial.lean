module

public import IBWS.DirectSpec

@[expose] public section

/-! # Radial propagation inside an annulus

Four rotations halve the boundary distance. Each rotation only uses the
function on a closed disk contained in the belt of the new scale. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem belt_of_rad {ζ q : ℂ} {t x r : ℝ}
    (hu : ‖ζ‖ = 1) (hx : x ≤ 1) (hinner : x+r ≤ 4*t) (houter : t/8+r ≤ x)
    (hq : ‖q - rad x ζ‖ ≤ r) : Belt t q := by
  have hc : ‖rad x ζ‖ = 1-x := by
    rw [rad, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hx), hu, mul_one]
  constructor
  · rw [norm_sub_rev] at hq
    linarith only [hinner, hc, hq, norm_sub_norm_le (rad x ζ) q]
  · linarith only [houter, hc, hq, norm_sub_norm_le q (rad x ζ)]

theorem belt_of_near_rad_double {ζ q : ℂ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hu : ‖ζ‖ = 1) (hq : ‖q - rad (2*t) ζ‖ ≤ t/4) : Belt t q :=
  belt_of_rad hu (by linarith only [ht']) (by linarith only [ht]) (by linarith only [ht]) hq

theorem belt_of_near_rad {ζ q : ℂ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hu : ‖ζ‖ = 1) (hq : ‖q - rad t ζ‖ ≤ t/4) : Belt t q :=
  belt_of_rad hu (by linarith only [ht']) (by linarith only [ht]) (by linarith only [ht]) hq

private theorem radial_move {f : ℂ → ℂ} {t U K x r : ℝ} {ζ q : ℂ}
    (hK : 0 ≤ K) (hu : ‖ζ‖ = 1)
    (ha : ∀ z, Belt t z → AnalyticAt ℂ f z)
    (hb : ∀ z, Belt t z → ‖f z‖ ≤ exp U)
    (hq : ‖q - rad x ζ‖ ≤ r) (hv : exp (U-K) ≤ ‖f q‖) (y R : ℝ)
    (hx : x ≤ 1) (hy : y ≤ x) (hinner : 2*x-y+2*r ≤ 4*t)
    (houter : 2*r ≤ y-t/8) (hstep : x-y+r ≤ 2*R) :
    ∃ z, ‖z - rad y ζ‖ ≤ R ∧ exp (U-7*K) ≤ ‖f z‖ := by
  have hdiff : ‖rad y ζ - rad x ζ‖ = x-y := by
    rw [rad, rad, ← sub_mul, ← Complex.ofReal_sub,
      show 1-y-(1-x) = x-y by ring, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hy),
      hu, mul_one]
  have hdist : ‖rad y ζ - q‖ ≤ x-y+r := by
    have h := dist_triangle (rad y ζ) (rad x ζ) q
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hdiff, norm_sub_rev (rad x ζ) q] at h
    exact h.trans (add_le_add le_rfl hq)
  have hinside (z : ℂ) (hz : ‖z - q‖ ≤ ‖rad y ζ - q‖) : Belt t z := by
    refine belt_of_rad (r := x-y+2*r) hu hx (by linarith only [hinner])
      (by linarith only [houter]) ?_
    have h := dist_triangle z q (rad x ζ)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    linarith only [h, hz, hdist, hq]
  obtain ⟨z, hclose, hval⟩ := rotate_good (q := q) (d := rad y ζ) hK
    (fun z hz => ha z (hinside z hz)) (fun z hz => hb z (hinside z hz)) hv
  exact ⟨z, by linarith only [hclose, hdist, hstep], hval⟩

/-- Halving the boundary distance multiplies the deficit by at most seven
to the fourth power, with the direction fixed throughout. -/
theorem radial {f : ℂ → ℂ} {ζ : ℂ} {t U B : ℝ} (ht : 0 < t) (ht' : t ≤ 1/16)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hu : ‖ζ‖ = 1)
    (ha : ∀ z, Belt t z → AnalyticAt ℂ f z)
    (hb : ∀ z, Belt t z → ‖f z‖ ≤ exp U) (hl : Low f (2*t) B ζ) :
    Low f t (2401*(U+B)) ζ := by
  obtain ⟨q, hq, hv⟩ := hl
  have hv' : exp (U-(U+B)) ≤ ‖f q‖ := by simpa using hv
  obtain ⟨q₁, hq₁, hv₁⟩ := radial_move (add_nonneg hU hB) hu ha hb hq hv'
    (3*t/2) (3*t/8) (by linarith only [ht']) (by linarith only [ht])
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
  obtain ⟨q₂, hq₂, hv₂⟩ := radial_move (by positivity) hu ha hb hq₁ hv₁
    t (7*t/16) (by linarith only [ht']) (by linarith only [ht])
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
  obtain ⟨q₃, hq₃, hv₃⟩ := radial_move (by positivity) hu ha hb hq₂ hv₂
    t (7*t/32) (by linarith only [ht']) le_rfl
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
  obtain ⟨q₄, hq₄, hv₄⟩ := radial_move (by positivity) hu ha hb hq₃ hv₃
    t (t/8) (by linarith only [ht']) le_rfl
    (by linarith only [ht]) (by linarith only [ht]) (by linarith only [ht])
  exact ⟨q₄, hq₄, (exp_le_exp.mpr (by linarith only [hU])).trans hv₄⟩

end IBWS.Interp.Direct
