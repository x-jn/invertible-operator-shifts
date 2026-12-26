module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- The logarithmic estimates isolate integer arithmetic from the L² pairing.
   h and g denote the potentials of x and y, with i + l = p. -/
namespace IBWS

theorem retained_gap {h g : ℤ → ℤ} {L M i l : ℤ}
    (hx : ∀ n : ℤ, |n| ≤ M → |n| - 2 * L ≤ h n)
    (hy : ∀ n : ℤ, |n| ≤ M → g n ≤ 2 * L - |n|)
    (hi : |i| ≤ M) (hl : |l| ≤ M) :
    |i + l| - 4 * L ≤ h i - g (-l) := by
  have hi' := hx i hi
  have hl' := hy (-l) (by simpa using hl)
  rw [abs_neg] at hl'
  have htri := abs_add_le i l
  omega

theorem omitted_gap {h g : ℤ → ℤ} {L M i l : ℤ}
    (hx : ∀ a b : ℤ, h a - h b ≤ |a - b|)
    (hy : ∀ a b : ℤ, g a - g b ≤ |a - b|)
    (gap : ∀ n : ℤ, M ≤ |n| → 2*M - 4*L ≤ h n - g n)
    (hout : M < |i| ∨ M < |l|) :
    2*M - 4*L - |i + l| ≤ h i - g (-l) := by
  rcases hout with hi | hl
  · have h₁ := gap i hi.le
    have h₂ := hy (-l) i
    rw [abs_sub_comm, sub_neg_eq_add] at h₂
    omega
  · have h₁ := gap (-l) (by simpa using hl.le)
    have h₂ := hx (-l) i
    rw [abs_sub_comm, sub_neg_eq_add] at h₂
    omega

theorem either_exponent (L M p : ℤ) (h : 16*L ≤ M) :
    8 * (4*L - |p|) ≤ -(6*M) ∨
    8 * (4*L - 2*M + |p|) ≤ -(6*M) := by
  by_cases hp : M ≤ |p|
  · left
    omega
  · right
    omega

/-- For a vanishing series either half of a partition controls the norm
of the retained terms. The test may depend on the convolution index. -/
theorem cut_sum_le {u : ℤ → ℂ} {W : ℤ → ℝ} (P : ℤ → Prop) [DecidablePred P]
    {C δ : ℝ} (hu : HasSum u 0) (hW : ∀ i, 0 ≤ W i) (hs : Summable W)
    (hC : (∑' i, W i) ≤ C) (hδ : 0 ≤ δ)
    (halt : (∀ i, P i → ‖u i‖ ≤ W i * δ) ∨ ∀ i, ¬ P i → ‖u i‖ ≤ W i * δ) :
    ‖∑' i, if P i then u i else 0‖ ≤ C * δ := by
  have hsum := hs.hasSum.mul_right δ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hδ)
  rcases halt with h | h
  · refine tsum_of_norm_bounded hsum fun i => ?_
    split
    · exact h i ‹P i›
    · rw [norm_zero]
      exact mul_nonneg (hW i) hδ
  · let v : ℤ → ℂ := fun i => if P i then 0 else u i
    have hdom : ∀ i, ‖v i‖ ≤ W i * δ := by
      intro i
      dsimp [v]
      split
      · rw [norm_zero]
        exact mul_nonneg (hW i) hδ
      · exact h i ‹¬P i›
    have hv : Summable v := Summable.of_norm_bounded hsum.summable hdom
    have heq : (fun i => if P i then u i else 0) = (fun i => u i - v i) := by
      funext i
      dsimp [v]
      split <;> simp
    rw [heq, (hu.sub hv.hasSum).tsum_eq, zero_sub, norm_neg]
    exact hv.hasSum.norm_le_of_bounded hsum hdom

/-- Weighted convolution bound. It suffices to control the weight ratio
on the cut or on its complement, whichever is cheaper. -/
theorem cut_ratio_le {w v : ℤ → ℝ} {F b : ℤ → ℂ} (M : ℕ) (p : ℤ)
    {C δ : ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hu : HasSum (fun i => F i * b (p-i)) 0)
    (hs : Summable (fun i => ‖F i‖ * w i * (‖b (p-i)‖ / v (i-p))) ∧
      (∑' i, ‖F i‖ * w i * (‖b (p-i)‖ / v (i-p))) ≤ C)
    (hδ : 0 ≤ δ)
    (halt : (∀ i : ℤ, |i| ≤ (M : ℤ) → |p-i| ≤ (M : ℤ) → v (i-p) / w i ≤ δ) ∨
      ∀ i : ℤ, (M : ℤ) < |i| ∨ (M : ℤ) < |p-i| → v (i-p) / w i ≤ δ) :
    ‖∑' i : ℤ, if |i| ≤ (M : ℤ) ∧ |p-i| ≤ (M : ℤ) then F i * b (p-i) else 0‖ ≤ C * δ := by
  have hpos (i : ℤ) : 0 ≤ ‖F i‖ * w i * (‖b (p-i)‖ / v (i-p)) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hw i).le) (div_nonneg (norm_nonneg _) (hv _).le)
  have hterm (i : ℤ) (hi : v (i-p) / w i ≤ δ) :
      ‖F i * b (p-i)‖ ≤ ‖F i‖ * w i * (‖b (p-i)‖ / v (i-p)) * δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (hpos i))
    have hw' := (hw i).ne'
    have hv' := (hv (i-p)).ne'
    rw [norm_mul]
    apply le_of_eq
    field_simp
  refine cut_sum_le (fun i => |i| ≤ (M : ℤ) ∧ |p-i| ≤ (M : ℤ)) hu hpos hs.1 hs.2 hδ ?_
  rcases halt with h | h
  · exact Or.inl fun i hi => hterm i (h i hi.1 hi.2)
  · exact Or.inr fun i hi => hterm i (h i (by omega))

end IBWS
