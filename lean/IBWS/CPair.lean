module

public import IBWS.EVSpec

@[expose] public section

/-! # A nonzero annihilating vector in the ordinary Hilbert sum

Removing the first weight gives the scalar sequence. The translated
comparison controls every convolution functional on the second fibre.
Reflection and conjugation of its original coordinates give an actual
square-summable vector annihilated by all these functionals. -/

noncomputable section
open scoped ComplexConjugate
namespace IBWS.Interp

variable {w : ℤ → ℝ}

theorem make_ev_pair {u f : ℤ → ℂ} {q : ℤ → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hc : ∀ k : ℤ, ∃ C : ℝ, ∀ i : ℤ, 1 / w i ≤ C * q (k-i))
    (hf : Summable (fun i => ‖f i‖ ^ 2)) (hu : Summable (fun i => ‖u i‖ ^ 2))
    (hnf : ∃ i, f i ≠ 0) (hnu : ∃ i, u i ≠ 0)
    (hz : ∀ k : ℤ, HasSum (fun i : ℤ => inner ℂ (u i)
      ((((w (-i))⁻¹ / q (i+k) : ℝ) : ℂ) * f (i+k))) 0) :
    ∃ F : ℤ → ℂ, (∃ i, F i ≠ 0) ∧ (∃ C : ℝ, 0 < C ∧ ∀ i, ‖F i‖ * q i ≤ C) ∧
      Testable w F ∧ (∃ b : Scalars, b ≠ 0 ∧ Kills w F b) := by
  let F (i : ℤ) := f i / (q i : ℂ)
  have hF (i : ℤ) : ‖F i‖ * q i = ‖f i‖ := by
    unfold F
    rw [norm_div, Complex.norm_of_nonneg (hq i).le,
      div_mul_cancel₀ _ (hq i).ne']
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := hnf
    exact ⟨j, div_ne_zero hj (by exact_mod_cast (hq j).ne')⟩
  · have hs : 0 ≤ ∑' i, ‖f i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
    refine ⟨(∑' i, ‖f i‖ ^ 2) + 1, by positivity, fun i => ?_⟩
    rw [hF]
    have hi : ‖f i‖ ^ 2 ≤ ∑' j, ‖f j‖ ^ 2 := hf.le_tsum i fun _ _ => sq_nonneg _
    nlinarith only [sq_nonneg (‖f i‖ - 1), hi, hs]
  · intro k
    obtain ⟨C,hC⟩ := hc k
    have hs : Summable (fun i : ℤ => ‖f (k-i)‖ ^ 2) :=
      (Equiv.subLeft k).summable_iff.mpr hf
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ (hs.mul_right (C^2))
    intro i
    rw [← mul_pow]
    apply pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hw i).le)
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg (F (k-i)))).trans_eq
      (by rw [mul_comm C, ← mul_assoc, hF])
  · have hu' : Summable (fun i : ℤ => ‖u (-i)‖ ^ 2) :=
      (Equiv.neg ℤ).summable_iff.mpr hu
    let b : Scalars := ⟨fun i => conj (u (-i)), memℓp_gen (by simpa using hu')⟩
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨j,hj⟩ := hnu
      intro e
      have h : conj (u (- -j)) = 0 := congrArg (fun x : Scalars => x (-j)) e
      exact hj (by simpa using h)
    · intro k
      apply (Equiv.neg ℤ).hasSum_iff.mp
      refine (hz k).congr_fun fun i => ?_
      change F (k - -i) * (conj (u (- -i)) / (w (-i) : ℂ)) = _
      simp only [F, neg_neg, show k - -i = i+k by omega, RCLike.inner_apply,
        Complex.ofReal_div, Complex.ofReal_inv]
      simp only [div_eq_mul_inv]
      ac_rfl

end IBWS.Interp
