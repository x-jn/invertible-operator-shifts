module

public import IBWS.RootPower
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

/-! # Intertwining positive roots on different Hilbert spaces -/

namespace IBWS

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The real continuous functional calculus respects an intertwiner between
self-adjoint operators. Approximate on the union of their spectra. -/
theorem cfc_intertwine {X : Op K} {Y : Op H} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (J : H →L[ℂ] K) (h : ∀ v, X (J v) = J (Y v)) (f : ℝ → ℝ) (hf : Continuous f)
    (v : H) : cfc f X (J v) = J (cfc f Y v) := by
  let s := spectrum ℝ X ∪ spectrum ℝ Y
  have hXs : spectrum ℝ X ⊆ s := Set.subset_union_left
  have hYs : spectrum ℝ Y ⊆ s := Set.subset_union_right
  have : CompactSpace s := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact ℝ X).union (spectrum.isCompact ℝ Y))
  have aux (g : C(s, ℝ)) : ∀ w : H,
      cfcHomSuperset hX hXs g (J w) = J (cfcHomSuperset hY hYs g w) := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      intro w
      have e : ContinuousMap.const s r = algebraMap ℝ C(s, ℝ) r := rfl
      rw [e, AlgHomClass.commutes, AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply,
        ContinuousLinearMap.algebraMap_apply, LinearMapClass.map_smul_of_tower J]
    | id => simpa only [cfcHomSuperset_id] using h
    | star_id => simpa only [map_star, cfcHomSuperset_id, hX.star_eq, hY.star_eq] using h
    | add g₁ g₂ ih₁ ih₂ =>
      intro w
      rw [map_add, map_add]
      exact (congrArg₂ (· + ·) (ih₁ w) (ih₂ w)).trans (map_add J _ _).symm
    | mul g₁ g₂ ih₁ ih₂ =>
      intro w
      rw [map_mul, map_mul]
      exact (congrArg (cfcHomSuperset hX hXs g₁) (ih₂ w)).trans (ih₁ _)
    | frequently g hg =>
      intro w
      exact tendsto_nhds_unique_of_frequently_eq
        (((cfcHomSuperset_continuous hX hXs).clm_apply (continuous_const (y := J w))).tendsto g)
        ((J.continuous.comp ((cfcHomSuperset_continuous hY hYs).clm_apply
          (continuous_const (y := w)))).tendsto g) (hg.mono fun _ e => e w)
  rw [cfc_apply f X hX hf.continuousOn, cfc_apply f Y hY hf.continuousOn]
  exact aux ((⟨f, hf⟩ : C(ℝ, ℝ)).restrict s) v

private theorem cfc_root_pow {X : Op H} (hX : 0 ≤ X) {n : ℕ} (hn : 0 < n) :
    cfc (fun t : ℝ => t ^ (n : ℝ)⁻¹) (X ^ n) = X := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← CFC.rpow_natCast X n hX, ← CFC.rpow_eq_cfc_real CFC.rpow_nonneg,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ hp.le (inv_nonneg.mpr hp.le) hX,
    mul_inv_cancel₀ hp.ne', CFC.rpow_one X hX]

/-- If the squared modulus intertwines with the corresponding even power of
a positive operator, its positive root intertwines with that operator. -/
theorem root_intertwine {V : Op K} {B : Op H} {m : ℕ} (hm : 0 < m) (hB : 0 ≤ B)
    (J : H →L[ℂ] K) (h : ∀ v, (star (V ^ m) * (V ^ m)) (J v) = J ((B ^ m * B ^ m) v))
    (v : H) : rootPower V m (J v) = J (B v) := by
  have hn : 0 < m + m := Nat.add_pos_left hm _
  have e (w : H) : (rootPower V m ^ (m+m)) (J w) = J ((B ^ (m+m)) w) := by
    rw [pow_add, pow_add, rootPower_pow V m hm, CFC.abs_mul_abs, h]
  have hX := (IsSelfAdjoint.of_nonneg (rootPower_nonneg V m)).pow (m+m)
  have hY := (IsSelfAdjoint.of_nonneg hB).pow (m+m)
  have key := cfc_intertwine hX hY J e (fun t : ℝ => t ^ ((m+m : ℕ) : ℝ)⁻¹)
    (Real.continuous_rpow_const (by positivity)) v
  rw [cfc_root_pow (rootPower_nonneg V m) hn, cfc_root_pow hB hn] at key
  exact key

end IBWS
