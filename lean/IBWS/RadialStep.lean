module

public import IBWS.AnalyticSpec
public import IBWS.Propagation

@[expose] public section

/-! # Radial propagation of a lower bound with zeros allowed

The first rotation targets the intermediate radius. Three more rotations
target the final radius. The whole disk of each application stays a distance
at least `t/8` from the unit circle. -/

noncomputable section
namespace IBWS.Interp

private theorem radial_move {f : ℂ → ℂ} {t U K x r : ℝ} {ζ q : ℂ}
    (ht : 0 < t) (hK : 0 ≤ K) (hζ : ‖ζ‖ = 1)
    (ha : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1-t/8 → ‖f z‖ ≤ Real.exp U)
    (hq : ‖q - rad x ζ‖ ≤ r) (hv : Real.exp (U-K) ≤ ‖f q‖) (y R : ℝ)
    (hx : x ≤ 1) (hy : y ≤ x) (hmargin : 2*r ≤ y-t/8) (hstep : x-y+r ≤ 2*R) :
    ∃ z, ‖z - rad y ζ‖ ≤ R ∧ Real.exp (U-7*K) ≤ ‖f z‖ := by
  have hcenter : ‖rad x ζ‖ = 1-x := by
    rw [rad, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hx), hζ, mul_one]
  have hdiff : ‖rad y ζ - rad x ζ‖ = x-y := by
    rw [rad, rad, ← sub_mul, ← Complex.ofReal_sub,
      show 1-y-(1-x) = x-y by ring, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hy),
      hζ, mul_one]
  have hdist : ‖rad y ζ - q‖ ≤ x-y+r := by
    have h := dist_triangle (rad y ζ) (rad x ζ) q
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hdiff, norm_sub_rev (rad x ζ) q] at h
    exact h.trans (add_le_add le_rfl hq)
  have hinside (z : ℂ) (hz : ‖z - q‖ ≤ ‖rad y ζ - q‖) : ‖z‖ ≤ 1-t/8 := by
    linarith only [hmargin, hcenter, hq, hz, hdist, norm_sub_norm_le z q,
      norm_sub_norm_le q (rad x ζ)]
  obtain ⟨z, hclose, hval⟩ := rotate_good (q := q) (d := rad y ζ) hK
    (fun z hz => ha z ((hinside z hz).trans_lt (by linarith)))
    (fun z hz => hb z (hinside z hz)) hv
  exact ⟨z, by linarith only [hclose, hdist, hstep], hval⟩

/-- Passing to half the boundary distance multiplies the deficit by at most
the fourth power of seven, independently of the point on the unit circle. -/
theorem good_step {f : ℂ → ℂ} {t U B : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (ha : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1-t/8 → ‖f z‖ ≤ Real.exp U)
    (h : Good f (2*t) B) : Good f t (2401 * (U+B)) := by
  intro ζ hζ
  obtain ⟨q, hq, hv⟩ := h ζ hζ
  have hv' : Real.exp (U-(U+B)) ≤ ‖f q‖ := by simpa using hv
  obtain ⟨q₁, hq₁, hv₁⟩ := radial_move ht (add_nonneg hU hB) hζ ha hb hq hv'
    (3*t/2) (3*t/8) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨q₂, hq₂, hv₂⟩ := radial_move ht (by positivity) hζ ha hb hq₁ hv₁
    t (7*t/16) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨q₃, hq₃, hv₃⟩ := radial_move ht (by positivity) hζ ha hb hq₂ hv₂
    t (7*t/32) (by linarith) le_rfl (by linarith) (by linarith)
  obtain ⟨q₄, hq₄, hv₄⟩ := radial_move ht (by positivity) hζ ha hb hq₃ hv₃
    t (t/8) (by linarith) le_rfl (by linarith) (by linarith)
  exact ⟨q₄, hq₄, (Real.exp_le_exp.mpr (by linarith only [hU])).trans hv₄⟩

end IBWS.Interp
