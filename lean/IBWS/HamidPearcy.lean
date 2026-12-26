module

public import IBWS.HPSpec
public import IBWS.ShiftLimit

@[expose] public section

/-! # A positive answer to Hamid–Pearcy Problem 4.4 -/

noncomputable section
open Filter
namespace IBWS
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {θ : ℝ} {P : ℤ → Op H} {p m : Op H} {T : Op (Seq H)}

/-- The concrete matrix result only needs the negative limit and two distinct
spectral values there. No restriction on eigenvalues is needed. -/
theorem hp_matrix (hθ : 0 < θ) (hlt : θ ≤ 1) (hb : ∀ i, InBand θ 1 (P i))
    (hc : ∀ i j, Commute (P i) (P j)) (hl : SOT (fun n : ℕ => P (-(n:ℤ))) m)
    (hn : Nonscalar m) (ht : Oriented (-1) (hpWeights P) T) : HasHyper T := by
  have h1 : InBand θ 1 (1 : Op H) := by
    refine ⟨zero_le_one, ?_⟩
    intro x hx
    have hmem : x ∈ spectrum ℝ (algebraMap ℝ (Op H) 1) := by simpa using hx
    have e : x = (1 : ℝ) := CFC.spectrum_algebraMap_subset (1 : ℝ) hmem
    rw [e]
    exact Set.right_mem_Icc.mpr hlt
  have hw (i : ℤ) : InBand θ 1 (hpWeights P i) := by
    unfold hpWeights
    split_ifs <;> first | exact hb _ | exact h1
  have hcom (i j : ℤ) : Commute (hpWeights P i) (hpWeights P j) := by
    unfold hpWeights
    split_ifs <;> simp [hc]
  apply oriented_hyper hθ hw hcom ht _ hn
  intro v
  apply (hl v).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp [centralPath, hpWeights, hn']

theorem HPData.hyper (h : HPData θ P p m) (ht : Oriented (-1) (hpWeights P) T) :
    HasHyper T := by
  apply hp_matrix h.pos h.lt.le (fun i => band_of_complex (h.positive i) (h.band i))
    h.commute h.minus _ ht
  apply nonscalar_of_spectrum (u := (θ : ℂ)) (v := ((1:ℝ) : ℂ))
  · rw [h.minus_spec]
    exact Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h.lt.le)
  · rw [h.minus_spec]
    exact Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h.lt.le)
  · exact Complex.ofReal_injective.ne h.lt.ne

theorem hamidPearcy : HP44 := by
  intro E _ _ _ _ _ θ P p m h T ht S e he
  exact hasHyper_unitary e he (h.hyper ht)

end IBWS
