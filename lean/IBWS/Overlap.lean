module

public import IBWS.Measure
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal

@[expose] public section

/-! Ordered overlap by the ergodicity of translations.

The countable set of translations eventually equal to one is a coset of
the dense subgroup of finite-support translations. The union of the
translates of any positive-measure set by this coset is therefore conull.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace IBWS

private def shiftsToOne : Set X := {s | ∀ᶠ k in atTop, s k = 1}

private theorem shiftsToOne_countable : shiftsToOne.Countable := by
  let S (n : ℕ) : Set X := {s | ∀ k ≥ n, s k = 1}
  have hf (n : ℕ) : (S n).Finite := by
    let f : X → ((k : Fin n) → ZMod (q k.val)) := fun x k => x k.val
    refine Set.Finite.of_injOn (f := f) (Set.mapsTo_univ _ _) ?_ (Set.finite_univ)
    intro x hx y hy hxy
    funext k
    by_cases hk : k < n
    · exact congrFun hxy ⟨k, hk⟩
    · exact (hx k (le_of_not_gt hk)).trans (hy k (le_of_not_gt hk)).symm
  refine (Set.countable_iUnion fun n => (hf n).countable).mono ?_
  intro s hs
  exact mem_iUnion.mpr (eventually_atTop.mp hs)

private theorem dense_finite_shifts :
    Dense {s : X | ∀ᶠ k in atTop, s k = 0} := by
  intro x
  let f : ℕ → X := fun n k => if k < n then x k else 0
  have hf : Tendsto f atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (ite_eq_left hn).symm
  refine mem_closure_of_tendsto hf (Eventually.of_forall fun n => ?_)
  change ∀ᶠ k in atTop, f n k = 0
  filter_upwards [eventually_ge_atTop n] with k hk
  exact ite_eq_right (not_lt.mpr hk)

private theorem ae_shift_to (A : Set X) (hA : MeasurableSet A) (ha : 0 < μX A) :
    ∀ᵐ y ∂μX, ∃ s ∈ shiftsToOne, s + y ∈ A := by
  let G := ⋃ s ∈ shiftsToOne, (s + ·) ⁻¹' A
  have hG : MeasurableSet G := MeasurableSet.biUnion shiftsToOne_countable
    fun s _ => (measurePreserving_add_left μX s).measurable hA
  have hmem (y : X) : y ∈ G ↔ ∃ s ∈ shiftsToOne, s + y ∈ A := by
    simp only [G, mem_iUnion₂, mem_preimage, exists_prop]
  have hd : Dense {t : X | (t +ᵥ ·) ⁻¹' G = G} := by
    refine dense_finite_shifts.mono ?_
    intro t ht
    change ∀ᶠ k in atTop, t k = 0 at ht
    change (t + ·) ⁻¹' G = G
    ext y
    rw [mem_preimage, hmem, hmem]
    constructor
    · rintro ⟨s, hs, hsy⟩
      refine ⟨s + t, ?_, by simpa only [add_assoc] using hsy⟩
      change ∀ᶠ k in atTop, s k = 1 at hs
      change ∀ᶠ k in atTop, (s + t) k = 1
      filter_upwards [hs, ht] with k hk ht'
      simp only [Pi.add_apply, hk, ht', add_zero]
    · rintro ⟨s, hs, hsy⟩
      refine ⟨s - t, ?_, by simpa only [← add_assoc, sub_add_cancel] using hsy⟩
      change ∀ᶠ k in atTop, s k = 1 at hs
      change ∀ᶠ k in atTop, (s - t) k = 1
      filter_upwards [hs, ht] with k hk ht'
      simp only [Pi.sub_apply, hk, ht', sub_zero]
  have h := aeconst_of_dense_setOfPred_preimage_vadd_eq
    (hG.nullMeasurableSet (μ := μX)) hd
  rcases eventuallyEmptyOrUniv_iff.mp h with hfull | hzero
  · exact hfull.mono fun y hy => (hmem y).mp hy
  · have hsub : ((1 : X) + ·) ⁻¹' A ⊆ G :=
      fun y hy => (hmem y).mpr ⟨1, Eventually.of_forall (fun _ => rfl), hy⟩
    have hz := measure_mono_null hsub (measure_eq_zero_iff_ae_notMem.mpr hzero)
    rw [measure_preimage_add] at hz
    exact (ha.ne' hz).elim

/-- There is a measure-preserving translation carrying a positive-measure
part of B into A whose late digits increase by one without wrapping. -/
theorem overlap (A B : Set X) (hA : MeasurableSet A) (_hB : MeasurableSet B)
    (ha : 0 < μX A) (hb : 0 < μX B) :
    ∃ (m : ℕ) (τ : X → X) (D : Set X),
      MeasurePreserving τ μX μX ∧ MeasurableSet D ∧
      0 < μX (B ∩ D ∩ τ ⁻¹' A) ∧ ∀ y ∈ D, Late (τ y) y m := by
  let D (n : ℕ) : Set X := {y | ∀ k ≥ n, (y k).val + 1 < q k}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    simp only [D, Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact (measurable_pi_apply (X := fun j : ℕ => ZMod (q j)) k)
      ((Set.to_countable {a : ZMod (q k) | a.val + 1 < q k}).measurableSet)
  have hpos : ∃ s ∈ shiftsToOne, ∃ n : ℕ,
      (∀ k ≥ n, s k = 1) ∧ 0 < μX (B ∩ D n ∩ (s + ·) ⁻¹' A) := by
    by_contra! hc
    have hall : ∀ᵐ y ∂μX, ∀ s ∈ shiftsToOne, ∀ n : ℕ,
        (∀ k ≥ n, s k = 1) → y ∉ B ∩ D n ∩ (s + ·) ⁻¹' A := by
      refine (ae_ball_iff shiftsToOne_countable).mpr fun s hs => ae_all_iff.mpr fun n => ?_
      by_cases hn : ∀ k ≥ n, s k = 1
      · exact (measure_eq_zero_iff_ae_notMem.mp
          (nonpos_iff_eq_zero.mp (hc s hs n hn))).mono fun _ hy _ => hy
      · exact ae_of_all _ fun _ h => (hn h).elim
    apply hb.ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hall, ae_shift_to A hA ha, μX_ae_interior] with y hy hyA hyD
    intro hyB
    obtain ⟨s, hs, hsy⟩ := hyA
    change ∀ᶠ k in atTop, s k = 1 at hs
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hs.and hyD)
    exact hy s hs n (fun k hk => (hn k hk).1) ⟨⟨hyB, fun k hk => (hn k hk).2.2⟩, hsy⟩
  obtain ⟨s, _, n, hs, hpos⟩ := hpos
  refine ⟨n, (s + ·), D n, measurePreserving_add_left μX s, hD n, hpos, ?_⟩
  intro y hy k hk
  have hk' := hy k hk
  have h1 : (1 : ZMod (q k)).val = 1 := ZMod.val_one'' (by omega)
  change (s k + y k).val = _
  rw [hs k hk, add_comm, ZMod.val_add_of_lt, h1]
  rwa [h1]

end IBWS
