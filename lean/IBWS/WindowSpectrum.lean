module

public import IBWS.StrongSpec

@[expose] public section

/-! # Separating two spectral values by continuous windows -/

namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Op H}

/-- A positive nonscalar limit admits two nonzero cutoffs with a strict gap. -/
theorem window_pair (hx : 0 ≤ X) (hns : Nonscalar X) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ cfc (lowWin a) X ≠ 0 ∧ cfc (highWin b) X ≠ 0 := by
  have hsa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg hx
  have hnt : (spectrum ℝ X).Nontrivial := by
    apply Set.not_subsingleton_iff.mp
    intro hs
    obtain ⟨r, hr⟩ : ∃ r : ℝ, spectrum ℝ X ⊆ {r} := by
      rcases hs.eq_empty_or_singleton with h | ⟨r, h⟩
      · exact ⟨0, h.subset.trans (Set.empty_subset _)⟩
      · exact ⟨r, h.subset⟩
    apply hns (r : ℂ)
    rw [Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact CFC.eq_algebraMap_of_spectrum_subset_singleton X r hr hsa
  obtain ⟨p, hp, q, hq, hpq⟩ := hnt.exists_lt
  obtain ⟨a, hpa, haq⟩ := exists_between hpq
  obtain ⟨b, hab, hbq⟩ := exists_between haq
  have detect (f : ℝ → ℝ) (hf : Continuous f) {x : ℝ} (hx' : x ∈ spectrum ℝ X)
      (hpos : 0 < f x) : cfc f X ≠ 0 := by
    intro he
    exact hpos.ne' (eqOn_of_cfc_eq_cfc (he.trans (cfc_zero ℝ X).symm)
      hf.continuousOn continuous_zero.continuousOn hsa hx')
  refine ⟨a, b, lt_of_le_of_lt (spectrum_nonneg_of_nonneg hx hp) hpa, hab, ?_, ?_⟩
  · apply detect _ (by unfold lowWin; fun_prop) hp
    exact lt_min zero_lt_one ((sub_pos.mpr hpa).trans_le (le_max_right 0 _))
  · apply detect _ (by unfold highWin; fun_prop) hq
    exact lt_min zero_lt_one ((sub_pos.mpr hbq).trans_le (le_max_right 0 _))

/-- Two distinct points of the complex spectrum rule out a scalar operator. -/
theorem nonscalar_of_spectrum {u v : ℂ} (hu : u ∈ spectrum ℂ X) (hv : v ∈ spectrum ℂ X)
    (hne : u ≠ v) : Nonscalar X := by
  intro z hz
  rw [hz, ← Algebra.algebraMap_eq_smul_one] at hu hv
  have huz : u = z := CFC.spectrum_algebraMap_subset z hu
  have hvz : v = z := CFC.spectrum_algebraMap_subset z hv
  exact hne (huz.trans hvz.symm)

end IBWS
