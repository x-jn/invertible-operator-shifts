module

public import IBWS.Blocks
public import IBWS.Reduction
public import IBWS.Uniqueness

@[expose] public section

/-! # Two-valued weights and separation at infinitely many crossings -/
noncomputable section
open MeasureTheory

namespace IBWS

def wA (x : X) (i : ℤ) : ℝ := 256 ^ hA x i

/-- The actual, rescaled, right shift weight on the edge from i to i+1. -/
def aA (i : ℤ) (x : X) : ℝ := (256 : ℝ)⁻¹ * wA x (i+1) / wA x i

theorem wA_pos (x : X) (i : ℤ) : 0 < wA x i := by
  unfold wA
  positivity

theorem wA_measurable (i : ℤ) : Measurable (fun x => wA x i) :=
  (measurable_of_countable (fun n : ℤ => (256 : ℝ)^n)).comp (measurable_hA i)

theorem aA_measurable (i : ℤ) : Measurable (aA i) :=
  (measurable_const.mul (wA_measurable (i+1))).div (wA_measurable i)

theorem aA_eq (i : ℤ) (x : X) :
    aA i x = (256 : ℝ)⁻¹ * (256 : ℝ)^(hA x (i+1) - hA x i) := by
  rw [aA, wA, wA, zpow_sub₀ (by norm_num : (256 : ℝ) ≠ 0), mul_div_assoc]

theorem aA_cases (i : ℤ) (x : X) : aA i x = 1 ∨ aA i x = (65536 : ℝ)⁻¹ := by
  rw [aA_eq]
  rcases hA_step x i with e | e <;> norm_num [e]

theorem aA_one (i : ℤ) : 0 < μX {x | aA i x = 1} := by
  obtain ⟨ho, hn⟩ := hA_event i 1 (Or.inl rfl)
  refine (ho.measure_pos μX hn).trans_le (measure_mono ?_)
  intro x hx
  change hA x (i+1) - hA x i = 1 at hx
  change aA i x = 1
  norm_num [aA_eq, hx]

theorem aA_small (i : ℤ) : 0 < μX {x | aA i x = (65536 : ℝ)⁻¹} := by
  obtain ⟨ho, hn⟩ := hA_event i (-1) (Or.inr rfl)
  refine (ho.measure_pos μX hn).trans_le (measure_mono ?_)
  intro x hx
  change hA x (i+1) - hA x i = -1 at hx
  change aA i x = (65536 : ℝ)⁻¹
  norm_num [aA_eq, hx]

theorem wA_le {x y : X} {i j d : ℤ} (h : hA x i - hA y j ≤ d) :
    wA x i ≤ (256 : ℝ)^d * wA y j := by
  apply (div_le_iff₀ (wA_pos y j)).mp
  unfold wA
  rw [← zpow_sub₀ (by norm_num : (256 : ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) h

theorem wA_uniform : UniformWeights wA := by
  refine ⟨wA_pos, wA_measurable, (256 : ℝ)^(1:ℤ), by norm_num, ?_⟩
  intro x i
  have h := hA_step x i
  exact ⟨wA_le (by omega), wA_le (by omega)⟩

theorem wA_prefix : PrefixBound wA := by
  intro m
  obtain ⟨D,hD⟩ := hA_prefix m
  exact ⟨(256 : ℝ)^(D:ℤ), by positivity, fun x y h i => wA_le (hD x y h i)⟩

theorem separatesA {T : V₂ μX →L[ℂ] V₂ μX} (hT : Realizes T wA 256⁻¹) :
    Separates T := by
  refine separates_of_unique wA_uniform hT wA_prefix ?_
  intro x y m h
  exact uniqueA (hA x) (hA y) (hA_lip x) (hA_lip y) (hA_cross h)

end IBWS
