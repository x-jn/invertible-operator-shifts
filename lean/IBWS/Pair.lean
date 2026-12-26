module

public import IBWS.Common

@[expose] public section

/-! # Converting a localized pairing into a bilateral convolution

We use representatives in the unweighted space. Consequently the second
sequence contains just one copy of the reflected weight. -/

open scoped ComplexConjugate
namespace IBWS

/-- The estimate is uniform in the translation of the second sequence. -/
private theorem translated_norm_bound (f u : ℤ → ℂ)
    (hf : Summable (fun i => ‖f i‖ ^ 2)) (hu : Summable (fun i => ‖u i‖ ^ 2))
    (p : ℤ) :
    Summable (fun i => ‖f i‖ * ‖u (i - p)‖) ∧
    (∑' i, ‖f i‖ * ‖u (i - p)‖) ≤ (∑' i, ‖f i‖ ^ 2) + ∑' i, ‖u i‖ ^ 2 := by
  have hp : HasSum (fun i => ‖u (i - p)‖ ^ 2) (∑' i, ‖u i‖ ^ 2) :=
    (Equiv.subRight p).hasSum_iff.mpr hu.hasSum
  have hs := hf.hasSum.add hp
  have hle : ∀ i, ‖f i‖ * ‖u (i - p)‖ ≤ ‖f i‖ ^ 2 + ‖u (i - p)‖ ^ 2 := by
    intro i
    nlinarith only [sq_nonneg (‖f i‖ - ‖u (i - p)‖), sq_nonneg ‖f i‖, sq_nonneg ‖u (i - p)‖]
  have hm := Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hle hs.summable
  exact ⟨hm, hasSum_le hle hm.hasSum hs⟩

/-- Select two nonzero sequences on the same pair of fibres. The zero sums
are obtained by translating the original index by `p`, preserving convergence. -/
theorem make_pair (w v : ℤ → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (f u : ℤ → ℂ) (hf : Summable (fun i => ‖f i‖ ^ 2))
    (hu : Summable (fun i => ‖u i‖ ^ 2))
    (hnf : ∃ i, f i ≠ 0) (hnu : ∃ i, u i ≠ 0)
    (h : ∀ p : ℤ, HasSum (fun i : ℤ =>
      inner ℂ (u i) (((v i / w (i + p) : ℝ) : ℂ) * f (i + p))) 0) :
    ∃ F b : ℤ → ℂ, ConvPair w v F b := by
  let F (i : ℤ) := f i / (w i : ℂ)
  let b (d : ℤ) := conj (u (-d)) * (v (-d) : ℂ)
  refine ⟨F, b, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hnf
    obtain ⟨j, hj⟩ := hnu
    refine ⟨a, -j, mul_ne_zero (div_ne_zero ha ?_) ?_⟩
    · exact_mod_cast (hw a).ne'
    · simp only [b, neg_neg]
      exact mul_ne_zero (by simpa using hj)
        (by exact_mod_cast (hv j).ne')
  · intro p
    apply (Equiv.addRight p).hasSum_iff.mp
    refine (h p).congr_fun fun i => ?_
    change F (i + p) * b (p - (i + p)) = _
    simp only [F, b, show -(p - (i + p)) = i by omega, RCLike.inner_apply,
      Complex.ofReal_div]
    simp only [div_eq_mul_inv]
    ac_rfl
  · have hF : ∀ i, ‖F i‖ * w i = ‖f i‖ := by
      intro i
      unfold F
      rw [norm_div, Complex.norm_of_nonneg (hw i).le,
        div_mul_cancel₀ _ (hw i).ne']
    have hb : ∀ d, ‖b d‖ / v (-d) = ‖u (-d)‖ := by
      intro d
      simp only [b, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hv (-d)).le,
        mul_div_cancel_right₀ _ (hv (-d)).ne']
    have hsf : 0 ≤ ∑' i, ‖f i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
    have hsu : 0 ≤ ∑' i, ‖u i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
    refine ⟨(∑' i, ‖f i‖ ^ 2) + (∑' i, ‖u i‖ ^ 2) + 1, by positivity, ?_, ?_, ?_⟩
    · intro i
      rw [hF]
      have hfi : ‖f i‖ ^ 2 ≤ ∑' j, ‖f j‖ ^ 2 :=
        hf.le_tsum i fun _ _ => sq_nonneg _
      nlinarith only [sq_nonneg (‖f i‖ - 1), hfi, hsu, hsf]
    · intro i
      rw [hb]
      have hui : ‖u (-i)‖ ^ 2 ≤ ∑' j, ‖u j‖ ^ 2 :=
        hu.le_tsum (-i) fun _ _ => sq_nonneg _
      nlinarith only [sq_nonneg (‖u (-i)‖ - 1), hui, hsu, hsf]
    · intro p
      have hbp (i : ℤ) : ‖b (p - i)‖ / v (i - p) = ‖u (i - p)‖ := by
        simpa only [neg_sub] using hb (p - i)
      simp_rw [hF, hbp]
      obtain ⟨hs, hs'⟩ := translated_norm_bound f u hf hu p
      exact ⟨hs, hs'.trans (le_add_of_nonneg_right zero_le_one)⟩

end IBWS
