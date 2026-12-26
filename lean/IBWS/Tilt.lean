module

public import IBWS.BasicsB
public import IBWS.Cut
public import IBWS.Truncate
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Centred two-sided cuts

The exponential tilt changes neither weighted norm. It multiplies the
convolution at each fixed index by one scalar. Consequently the same
absolute-sum budget works at every crossing, even as the slope tends to zero.
-/

namespace IBWS

private theorem tilt_first (F : ℤ → ℂ) (h : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    ‖tilt F c i‖ * Real.exp (center h c i) = ‖F i‖ * Real.exp (h i) := by
  rw [tilt, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
    ← Real.exp_add, center, show -c * i + (h i + c * i) = h i by ring]

private theorem tilt_second (b : ℤ → ℂ) (g : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    ‖tilt b c i‖ / Real.exp (center g c (-i)) = ‖b i‖ / Real.exp (g (-i)) := by
  rw [tilt, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_div_assoc,
    ← Real.exp_sub, center, Int.cast_neg, show -c * i - (g (-i) + c * -(i:ℝ)) = -g (-i)
      by ring, Real.exp_neg, div_eq_mul_inv]

private theorem tilt_zero {F b : ℤ → ℂ} (c : ℝ) (p : ℤ)
    (hz : HasSum (fun i => F i * b (p-i)) 0) :
    HasSum (fun i => tilt F c i * tilt b c (p-i)) 0 := by
  have hs := hz.mul_right (Real.exp (-c * (p:ℝ)) : ℂ)
  rw [zero_mul] at hs
  refine hs.congr_fun fun i => ?_
  dsimp only [tilt]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, Int.cast_sub,
    show -c * i + -c * ((p:ℝ) - i) = -c * p by ring]

/-- Large translations use the retained part, small translations the omitted
part. The factor `6 * L` enters only through the latter estimate. -/
private theorem centered_ratio {h g : ℤ → ℝ} {L M : ℕ} {c : ℝ} (hc : 0 < c)
    (H : BCut h g L M c) (p : ℤ) :
    (∀ i : ℤ, |i| ≤ (M:ℤ) → |p-i| ≤ (M:ℤ) →
      Real.exp (g (i-p)) / Real.exp (h i) ≤ Real.exp (16 * L - c * M)) ∨
    ∀ i : ℤ, (M:ℤ) < |i| ∨ (M:ℤ) < |p-i| →
      Real.exp (g (i-p)) / Real.exp (h i) ≤ Real.exp (16 * L - c * M) := by
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  rcases le_total (M:ℝ) |(p:ℝ)| with hp | hp
  · left
    intro i hi hj
    rw [← Real.exp_sub, Real.exp_le_exp]
    have hy := H.yin (i-p) (by rw [abs_sub_comm]; exact hj)
    have ht : (M:ℝ) ≤ |(i:ℝ)| + |((i-p:ℤ):ℝ)| := by
      rw [Int.cast_sub]
      apply hp.trans
      simpa only [sub_sub_cancel] using abs_sub (i:ℝ) ((i:ℝ) - p)
    have hu := mul_le_mul_of_nonneg_left ht hc.le
    rw [mul_add] at hu
    linarith only [hL, hu, H.xin i hi, hy]
  · right
    intro i hi
    rw [← Real.exp_sub, Real.exp_le_exp]
    have hu := mul_le_mul_of_nonneg_left hp hc.le
    rcases hi with hi | hj
    · have hl := H.ylip (i-p) i
      rw [show i-p-i = -p by omega, Int.cast_neg, abs_neg] at hl
      linarith only [hL, hu, hl, H.gap i hi.le]
    · have hl := H.xlip (i-p) i
      rw [show i-p-i = -p by omega, Int.cast_neg, abs_neg] at hl
      rw [abs_sub_comm] at hj
      linarith only [hL, hu, hl, H.gap (i-p) hj.le]

/-- One uniform budget controls both centred Laurent cuts and all
coefficients of their product, independently of the crossing. -/
theorem tilted_bounds {h g : ℤ → ℝ} {F b : ℤ → ℂ}
    (hf : ConvPair (fun i => Real.exp (h i)) (fun i => Real.exp (g i)) F b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L M : ℕ) (c : ℝ), 0 < c → BCut (center h c) (center g c) L M c →
      (∀ i : ℤ, |i| ≤ (M:ℤ) →
        ‖tilt F c i‖ ≤ C * Real.exp (4 * L) * Real.exp (-c * |(i:ℝ)|)) ∧
      (∀ i : ℤ, |i| ≤ (M:ℤ) →
        ‖tilt b c i‖ ≤ C * Real.exp (4 * L) * Real.exp (-c * |(i:ℝ)|)) ∧
      (∀ k : ℕ, ‖(cutPoly (tilt F c) M * cutPoly (tilt b c) M).coeff k‖ ≤
        C * Real.exp (16 * L - c * M)) := by
  obtain ⟨A, _, hF, hb, hs⟩ := hf.bound
  let C := max 1 A
  have hAC : A ≤ C := le_max_right _ _
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro L M c hc H
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hn : ‖tilt F c i‖ ≤ C / Real.exp (center h c i) := by
      rw [le_div_iff₀ (Real.exp_pos _), tilt_first]
      exact (hF i).trans hAC
    refine hn.trans ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [H.xin i hi])) hC
  · intro i hi
    have hn : ‖tilt b c i‖ ≤ C * Real.exp (center g c (-i)) := by
      rw [← div_le_iff₀ (Real.exp_pos _), tilt_second]
      exact (hb i).trans hAC
    refine hn.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have hy := H.yin (-i) (by simpa using hi)
    rw [Int.cast_neg, abs_neg] at hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy])) hC
  · intro k
    rw [cutPoly_mul_coeff]
    let p := (k:ℤ) - 2*M
    refine cut_ratio_le (w := fun i => Real.exp (center h c i))
      (v := fun i => Real.exp (center g c i)) M p (fun _ => Real.exp_pos _)
      (fun _ => Real.exp_pos _) (tilt_zero c p (hf.zero p)) ?_ (Real.exp_pos _).le
      (centered_ratio hc H p)
    have hb' (i : ℤ) :
        ‖tilt b c (p-i)‖ / Real.exp (center g c (i-p)) = ‖b (p-i)‖ / Real.exp (g (i-p)) := by
      simpa only [neg_sub] using tilt_second b g c (p-i)
    simp_rw [tilt_first, hb']
    exact ⟨(hs p).1, (hs p).2.trans hAC⟩

end IBWS
