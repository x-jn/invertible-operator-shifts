module

public import IBWS.Integration
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import IBWS.Tests

@[expose] public section

/-! # Localizing the commutant pairing

We first test a single integrable fibre pairing on every measurable set.
Only after deducing almost everywhere vanishing do we intersect the countably
many conull sets indexed by the displacement.
-/

noncomputable section
open MeasureTheory

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- If every measurable restriction of the second vector annihilates the first
one under the Hilbert pairing, then the fibre pairing sums to zero a.e. -/
theorem ae_inner_sum_zero (u v : V₂ μ)
    (h : ∀ E : Set α, MeasurableSet E → ∃ z : V₂ μ, inner ℂ u z = 0 ∧
      ∀ i : ℤ, ∀ᵐ y ∂μ, (z i) y = E.indicator (fun x => (v i) x) y) :
    ∀ᵐ y ∂μ, HasSum (fun i : ℤ => inner ℂ ((u i) y) ((v i) y)) 0 := by
  obtain ⟨hint, _, hsum⟩ := pair_integral u v
  have hzero : (fun y => ∑' i : ℤ, inner ℂ ((u i) y) ((v i) y)) =ᵐ[μ] 0 := by
    apply hint.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro E hE _
    obtain ⟨z, huz, hz⟩ := h E hE
    rw [← integral_indicator hE, ← huz, (pair_integral u z).2.1]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hz] with y hy
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE]
      exact tsum_congr fun i => by rw [hy i, Set.indicator_of_mem hyE]
    · rw [Set.indicator_of_notMem hyE]
      have hz0 (i : ℤ) : (z i) y = 0 := (hy i).trans (Set.indicator_of_notMem hyE _)
      simp [hz0]
  filter_upwards [hzero, hsum] with y hy hs
  have he : (∑' i : ℤ, inner ℂ ((u i) y) ((v i) y)) = 0 := hy
  exact he ▸ hs.hasSum

/-- A single conull set works for all integral displacements of a test map.
The inner product is conjugate-linear in the first argument. -/
theorem localized {w : α → ℤ → ℝ} {s : ℝ} {T : V₂ μ →L[ℂ] V₂ μ}
    (hw : UniformWeights w) (hT : Realizes T w s) {τ : α → α}
    (hτ : MeasurePreserving τ μ μ) {D : Set α} (hD : MeasurableSet D)
    (hK : ∃ K : ℝ, 0 < K ∧ ∀ y ∈ D, ∀ i, w y i ≤ K * w (τ y) i)
    (f u : V₂ μ)
    (h : ∀ C : V₂ μ →L[ℂ] V₂ μ, C ∘L T = T ∘L C → inner ℂ u (C f) = 0) :
    ∀ᵐ y ∂μ, y ∈ D → ∀ p : ℤ, HasSum (fun i : ℤ => inner ℂ ((u i) y)
      (((w y i / w (τ y) (i+p) : ℝ) : ℂ) * (f (i+p)) (τ y))) 0 := by
  suffices hp : ∀ p : ℤ, ∀ᵐ y ∂μ, y ∈ D → HasSum (fun i : ℤ => inner ℂ ((u i) y)
      (((w y i / w (τ y) (i+p) : ℝ) : ℂ) * (f (i+p)) (τ y))) 0 by
    filter_upwards [ae_all_iff.mpr hp] with y hy hyD p using hy p hyD
  intro p
  obtain ⟨C, _, hC⟩ := exists_test hw hT hτ hD hK p
  have hrestr : ∀ E : Set α, MeasurableSet E → ∃ z : V₂ μ, inner ℂ u z = 0 ∧
      ∀ i : ℤ, ∀ᵐ y ∂μ, (z i) y = E.indicator (fun x => (C f i) x) y := by
    intro E hE
    obtain ⟨K, hpos, hbound⟩ := hK
    obtain ⟨C', hcomm, hC'⟩ := exists_test hw hT hτ (hD.inter hE)
      ⟨K, hpos, fun y hy => hbound y hy.1⟩ p
    refine ⟨C' f, h C' hcomm, ?_⟩
    intro i
    filter_upwards [hC' f i, hC f i] with y hy' hy
    rw [hy']
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, hy]
      by_cases hyD : y ∈ D
      · rw [Set.indicator_of_mem (show y ∈ D ∩ E from ⟨hyD, hyE⟩), Set.indicator_of_mem hyD]
      · rw [Set.indicator_of_notMem (show y ∉ D ∩ E from fun hm => hyD hm.1),
          Set.indicator_of_notMem hyD]
    · rw [Set.indicator_of_notMem hyE,
        Set.indicator_of_notMem (show y ∉ D ∩ E from fun hm => hyE hm.2)]
  filter_upwards [ae_inner_sum_zero u (C f) hrestr, ae_all_iff.mpr (hC f)] with y hsum hy hyD
  exact hsum.congr_fun fun i => by rw [hy i, Set.indicator_of_mem hyD]

end IBWS
