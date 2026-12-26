module

public import IBWS.Common

@[expose] public section

/-!
# Signs from finite-coordinate thresholds

The enumeration may be any bijection. Finiteness of every fibre of the first
projection ensures that the late comparisons are uniform in both points of X.
-/

noncomputable section
open Filter
namespace IBWS

/-- The second coordinate encodes the threshold `r.val + 1`. -/
abbrev Threshold := (k : ℕ) × Fin (q k - 1)

theorem q_ge_two (k : ℕ) : 2 ≤ q k :=
  one_lt_pow (by decide : (1 : ℕ) < 2) (Nat.succ_ne_zero k)

/-- Block numbers start at zero. -/
def threshold : ℕ ≃ Threshold := by
  letI : ∀ k : ℕ, Nonempty (Fin (q k - 1)) :=
    fun k => ⟨⟨0, by have := q_ge_two k; omega⟩⟩
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ Threshold))

def sigma (j : ℕ) (x : X) : ℤ :=
  if (threshold j).2.val + 1 ≤ (x (threshold j).1).val then 1 else -1

theorem sigma_threshold (k : ℕ) (r : Fin (q k - 1)) (x : X) :
    sigma (threshold.symm ⟨k, r⟩) x = if r.val + 1 ≤ (x k).val then 1 else -1 := by
  unfold sigma
  rw [threshold.apply_symm_apply]

theorem sigma_cases (j : ℕ) (x : X) : sigma j x = 1 ∨ sigma j x = -1 := by
  unfold sigma
  split <;> simp

theorem continuous_sigma (j : ℕ) : Continuous (sigma j) := by
  let f : ZMod (q (threshold j).1) → ℤ :=
    fun z => if (threshold j).2.val + 1 ≤ z.val then 1 else -1
  exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply (threshold j).1)

theorem measurable_sigma (j : ℕ) : Measurable (sigma j) := by
  let f : ZMod (q (threshold j).1) → ℤ :=
    fun z => if (threshold j).2.val + 1 ≤ z.val then 1 else -1
  exact (measurable_of_countable f).comp (measurable_pi_apply (threshold j).1)

theorem sigma_nontrivial (j : ℕ) :
    (∃ x : X, sigma j x = 1) ∧ (∃ x : X, sigma j x = -1) := by
  constructor
  · refine ⟨fun k => ((q k - 1 : ℕ) : ZMod (q k)), ?_⟩
    unfold sigma
    have h := q_ge_two (threshold j).1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ite_eq_left (threshold j).2.isLt
  · refine ⟨fun _ => 0, ?_⟩
    simp [sigma]

/-- Only finitely many thresholds involve any given coordinate. -/
theorem tendsto_threshold_fst : Tendsto (fun j => (threshold j).1) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro k
  refine (Set.finite_range (fun r : Fin (q k - 1) => threshold.symm ⟨k, r⟩)).subset ?_
  intro j hj
  change (threshold j).1 = k at hj
  subst k
  exact ⟨(threshold j).2, threshold.symm_apply_apply j⟩

theorem sigma_tail (m : ℕ) :
    ∃ J : ℕ, ∀ x y : X, Late x y m → ∀ j ≥ J, sigma j y ≤ sigma j x := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (tendsto_threshold_fst.eventually (eventually_ge_atTop m))
  refine ⟨J, fun x y hxy j hj => ?_⟩
  have h := hxy (threshold j).1 (hJ j hj)
  unfold sigma
  split_ifs <;> omega

/-- Choose a coordinate so far out that every one of its thresholds occurs
after the specified prefix of blocks. -/
theorem exists_late_coordinate (m J : ℕ) :
    ∃ k ≥ m, ∀ r : Fin (q k - 1), J ≤ threshold.symm ⟨k, r⟩ := by
  let f := fun j => (threshold j).1
  let k := max m ((Finset.range J).sup f + 1)
  refine ⟨k, le_max_left _ _, fun r => ?_⟩
  by_contra! h
  have h₁ : f (threshold.symm ⟨k, r⟩) ≤ (Finset.range J).sup f :=
    Finset.le_sup (Finset.mem_range.mpr h)
  have h₂ : (Finset.range J).sup f + 1 ≤ k := le_max_right _ _
  rw [show f (threshold.symm ⟨k, r⟩) = k from congrArg Sigma.fst (threshold.apply_symm_apply _)] at h₁
  omega

theorem sigma_cross {x y : X} {m : ℕ} (h : Late x y m) (J : ℕ) :
    ∃ j ≥ J, sigma j x = 1 ∧ sigma j y = -1 := by
  obtain ⟨k, hkm, hk⟩ := exists_late_coordinate m J
  have hxy := h k hkm
  have hx := (x k).val_lt
  let r : Fin (q k - 1) := ⟨(y k).val, by omega⟩
  refine ⟨_, hk r, ?_⟩
  rw [sigma_threshold, sigma_threshold]
  exact ⟨ite_eq_left hxy.ge, ite_eq_right (Nat.not_succ_le_self _)⟩

theorem sigma_signs {x : X} {m : ℕ}
    (h : ∀ k ≥ m, 0 < (x k).val ∧ (x k).val + 1 < q k) (J : ℕ) :
    (∃ j ≥ J, sigma j x = 1) ∧ (∃ j ≥ J, sigma j x = -1) := by
  obtain ⟨k, hkm, hk⟩ := exists_late_coordinate m J
  obtain ⟨hx, hx'⟩ := h k hkm
  constructor
  · refine ⟨_, hk ⟨0, by omega⟩, ?_⟩
    rw [sigma_threshold]
    exact ite_eq_left hx
  · refine ⟨_, hk ⟨(x k).val, by omega⟩, ?_⟩
    rw [sigma_threshold]
    exact ite_eq_right (Nat.not_succ_le_self _)

/-- The equiprobable split on coordinate k. -/
def midIndex (k : ℕ) : ℕ :=
  threshold.symm ⟨k, ⟨2^k - 1, by
    have h : 0 < 2^k := by positivity
    rw [q, pow_succ]
    omega⟩⟩

theorem tendsto_midIndex : Tendsto midIndex atTop atTop := by
  apply Function.Injective.nat_tendsto_atTop
  intro k l h
  exact congrArg Sigma.fst (threshold.symm.injective h)

theorem sigma_midIndex (k : ℕ) (x : X) :
    sigma (midIndex k) x = if 2^k ≤ (x k).val then 1 else -1 := by
  rw [midIndex, sigma_threshold]
  have h : (2:ℕ)^k - 1 + 1 = 2^k := Nat.sub_add_cancel (show 0 < (2:ℕ)^k by positivity)
  simp only [h]

end IBWS
