module

public import IBWS.Hyper
public import IBWS.Oriented

@[expose] public section

/-! # Reversal of shifts and transport of hyperinvariance -/

noncomputable section
open ContinuousLinearMap (adjoint)

namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℤ} {W : ℤ → Op H} {T : Op (Seq H)}

/-- The adjoint traverses each edge in reverse. Its weight is indexed by
the original input of the edge, which is now its output. -/
theorem oriented_adjoint (ht : Oriented d W T) (hp : ∀ i, 0 ≤ W i) :
    Oriented (-d) (fun i => W (i-d)) (adjoint T) := by
  intro f i
  rw [← sub_eq_add_neg]
  apply ext_inner_left ℂ
  intro v
  rw [← lp.inner_single_left (𝕜 := ℂ) (i-d) v (adjoint T f),
    ContinuousLinearMap.adjoint_inner_right, ht.single_next, sub_add_cancel, lp.inner_single_left]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (hp (i-d))).isSymmetric v (f i)

/-- Taking adjoints exchanges the two vectors in the separation test. -/
theorem hasHyper_of_adjoint {V : Op H} (h : HasHyper (adjoint V)) : HasHyper V := by
  rw [hasHyper_iff_not_separates] at h ⊢
  intro hs
  apply h
  intro f u hf hu
  obtain ⟨D, hd, hne⟩ := hs u f hu hf
  refine ⟨adjoint D, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.adjoint_comp] using
      congrArg (fun A : Op H => adjoint A) hd.symm
  · rw [ContinuousLinearMap.adjoint_inner_right]
    exact fun hz => hne (inner_eq_zero_symm.mp hz)

/-- A unitary intertwiner transports the entire commutant and preserves
all its matrix coefficients. -/
theorem hasHyper_unitary {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S : Op E} {V : Op H} (e : E ≃ₗᵢ[ℂ] H)
    (he : ∀ x, e (S x) = V (e x)) (h : HasHyper V) : HasHyper S := by
  rw [hasHyper_iff_not_separates] at h ⊢
  intro hs
  apply h
  intro f u hf hu
  obtain ⟨D, hd, hne⟩ := hs (e.symm f) (e.symm u) (by simpa using hf) (by simpa using hu)
  refine ⟨(e : E →L[ℂ] H) ∘L D ∘L (e.symm : H →L[ℂ] E), ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change e (D (e.symm (V x))) = V (e (D (e.symm x)))
    have hx : e.symm (V x) = S (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    rw [hx, ← he]
    exact congrArg e (DFunLike.congr_fun hd (e.symm x))
  · change inner ℂ u (e (D (e.symm f))) ≠ 0
    rw [← e.symm.inner_map_map u (e (D (e.symm f))), e.symm_apply_apply]
    exact hne

end IBWS
