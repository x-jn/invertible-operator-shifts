module

public import IBWS.TorusTail
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal

@[expose] public section

/-! # Overlap with prescribed tail translation on the infinite torus

A countable dense family of finite-coordinate changes suffices. Saturating
the target by finite words in these changes and their negatives gives a
conull set, just as in the discrete model. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace IBWS.Interp

private def drift : Y := fun k => (delta k : UnitAddCircle)

private theorem dense_prefixes : Dense {s : Y | ∀ᶠ k in atTop, s k = 0} := by
  intro x
  let f : ℕ → Y := fun n k => if k < n then x k else 0
  have hf : Tendsto f atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (ite_eq_left hn).symm
  refine mem_closure_of_tendsto hf (Eventually.of_forall fun n => ?_)
  change ∀ᶠ k in atTop, f n k = 0
  filter_upwards [eventually_ge_atTop n] with k hk
  exact ite_eq_right (not_lt.mpr hk)

/-- The translation can depend on the starting point, but is chosen from a
fixed countable set. This countability will give a single positive overlap. -/
private theorem shifts_to (A : Set Y) (hA : MeasurableSet A) (ha : 0 < ν A) :
    ∃ S : Set Y, S.Countable ∧ (∀ s ∈ S, ∀ᶠ k in atTop, s k = drift k) ∧
      ∀ᵐ y ∂ν, ∃ s ∈ S, s + y ∈ A := by
  obtain ⟨P,hP,hc,hd⟩ := dense_prefixes.exists_countable_dense_subset
  let : Countable P := hc.to_subtype
  let atom (v : P × Bool) : Y := if v.2 then v.1.val else -v.1.val
  let S := Set.range (fun l : List (P × Bool) => (l.map atom).sum + drift)
  have hS : S.Countable := countable_range _
  refine ⟨S,hS,?_,?_⟩
  · rintro _ ⟨l,rfl⟩
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha' : ∀ᶠ k in atTop, atom a k = 0 := by
        filter_upwards [show ∀ᶠ k in atTop, a.1.val k = 0 from hP a.1.property] with k hk
        simp [atom, apply_ite (fun t : Y => t k), hk]
      filter_upwards [ha', ih] with k hk he
      simpa only [List.map_cons, List.sum_cons, add_assoc, Pi.add_apply, hk, zero_add]
        using he
  let G := ⋃ s ∈ S, (s + ·) ⁻¹' A
  have hG : MeasurableSet G := MeasurableSet.biUnion hS
    fun s _ => (measurePreserving_add_left ν s).measurable hA
  have hmem (y : Y) : y ∈ G ↔ ∃ s ∈ S, s + y ∈ A := by
    simp only [G, mem_iUnion₂, mem_preimage, exists_prop]
  have hd' : Dense {t : Y | (t +ᵥ ·) ⁻¹' G = G} := by
    refine hd.mono ?_
    intro t ht
    change (t + ·) ⁻¹' G = G
    ext y
    rw [mem_preimage, hmem, hmem]
    constructor
    · rintro ⟨_,⟨l,rfl⟩,hsy⟩
      refine ⟨_,⟨(⟨t,ht⟩, true) :: l,rfl⟩,?_⟩
      change (t + (l.map atom).sum + drift) + y ∈ A
      rw [add_assoc t _ drift, add_comm t _, add_assoc]
      exact hsy
    · rintro ⟨_,⟨l,rfl⟩,hsy⟩
      refine ⟨_,⟨(⟨t,ht⟩, false) :: l,rfl⟩,?_⟩
      change (-t + (l.map atom).sum + drift) + (t+y) ∈ A
      rw [add_assoc (-t) _ drift, add_comm (-t) _, add_assoc, neg_add_cancel_left]
      exact hsy
  have : ErgodicVAdd Y Y ν := instErgodicVAddOfIsAddLeftInvariant
  have h := aeconst_of_dense_setOfPred_preimage_vadd_eq
    (hG.nullMeasurableSet (μ := ν)) hd'
  rcases eventuallyEmptyOrUniv_iff.mp h with hfull | hzero
  · exact hfull.mono fun y hy => (hmem y).mp hy
  · have hsub : (drift + ·) ⁻¹' A ⊆ G := fun y hy =>
      (hmem y).mpr ⟨drift,⟨[],by simp⟩,hy⟩
    have hz := measure_mono_null hsub (measure_eq_zero_iff_ae_notMem.mpr hzero)
    rw [measure_preimage_add] at hz
    exact (ha.ne' hz).elim

/-- A single measure-preserving translation has positive overlap and raises
every sufficiently late digit, with a common cutoff on the test set. -/
theorem torus_overlap (A B : Set Y) (hA : MeasurableSet A) (_hB : MeasurableSet B)
    (ha : 0 < ν A) (hb : 0 < ν B) :
    ∃ (m : ℕ) (τ : Y → Y) (D : Set Y), MeasurePreserving τ ν ν ∧ MeasurableSet D ∧
      0 < ν ((B ∩ D) ∩ τ ⁻¹' A) ∧ ∀ y ∈ D, Rises (digit (τ y)) (digit y) m := by
  obtain ⟨S,hS,htail,hs⟩ := shifts_to A hA ha
  let D (s : Y) (n : ℕ) : Set Y := {y | Rises (digit (s + y)) (digit y) n}
  have hD (s : Y) (n : ℕ) : MeasurableSet (D s n) := by
    simp only [D, Rises, Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun ((digit_measurable k).comp (measurePreserving_add_left ν s).measurable)
      ((digit_measurable k).add measurable_const)
  suffices ∃ s ∈ S, ∃ n : ℕ, 0 < ν ((B ∩ D s n) ∩ (s + ·) ⁻¹' A) by
    obtain ⟨s,_,n,hpos⟩ := this
    exact ⟨n,(s + ·),D s n,measurePreserving_add_left ν s,hD s n,hpos,fun _ h => h⟩
  by_contra! hc
  have hall : ∀ᵐ y ∂ν, ∀ s ∈ S, ∀ n : ℕ, y ∉ (B ∩ D s n) ∩ (s + ·) ⁻¹' A := by
    refine (ae_ball_iff hS).mpr fun s h => ae_all_iff.mpr fun n => ?_
    exact measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp (hc s h n))
  apply hb.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hall, hs, torus_tail] with y hy hyA hyD
  intro hyB
  obtain ⟨s, h, hsy⟩ := hyA
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((htail s h).and hyD)
  refine hy s h n ⟨⟨hyB, ?_⟩, hsy⟩
  intro k hk
  obtain ⟨he,hd⟩ := hn k hk
  simpa only [digit,Pi.add_apply,he,drift] using hd

end IBWS.Interp
