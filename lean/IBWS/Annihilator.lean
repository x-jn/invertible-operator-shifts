module

public import IBWS.EVSpec

@[expose] public section

/-! # A closed translation-invariant convolution annihilator

The weight is absorbed into the Hilbert coordinates. Each scalar equation
is the orthogonality condition against a translated, weighted test vector.
-/

noncomputable section
open scoped ComplexConjugate
namespace IBWS.Interp

variable {F : ℤ → ℂ} {w : ℤ → ℝ} {T R : ScalarOp}

private theorem shift_cancel (x : ℂ) (a b : ℝ) (ha : 0 < a) :
    ((a / b : ℝ) : ℂ) * x / (a : ℂ) = x / (b : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, mul_comm, mul_div_right_comm,
    mul_div_cancel_right₀ _ ha']

private theorem Kills.forward (hw : ∀ i, 0 < w i) (ho : Ordinary w T R)
    {x : Scalars} (hx : Kills w F x) : Kills w F (T x) := by
  intro k
  apply (Equiv.addRight (1 : ℤ)).hasSum_iff.mp
  refine (hx (k-1)).congr_fun fun i => ?_
  change F (k-(i+1)) * (T x (i+1) / (w (i+1) : ℂ)) = _
  rw [ho.1, shift_cancel _ _ _ (hw (i+1)), show k-(i+1) = k-1-i by omega]

private theorem Kills.backward (hw : ∀ i, 0 < w i) (ho : Ordinary w T R)
    {x : Scalars} (hx : Kills w F x) : Kills w F (R x) := by
  intro k
  have hs := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hx (k+1))
  refine hs.congr_fun fun i => ?_
  change F (k-i) * (R x i / (w i : ℂ)) =
    F (k+1-(i+1)) * (x (i+1) / (w (i+1) : ℂ))
  rw [ho.2.1, shift_cancel _ _ _ (hw i), add_sub_add_right_eq_sub]

/-- Realize the simultaneous convolution constraints by Hilbert orthogonality. -/
private theorem test_vectors (hw : ∀ i, 0 < w i) (ht : Testable w F) :
    ∃ u : ℤ → Scalars, (∀ k i, u k i = conj (F (k-i) / (w i : ℂ))) ∧
      ∀ x : Scalars, (∀ k, inner ℂ (u k) x = 0) ↔ Kills w F x := by
  let a (k i : ℤ) : ℂ := conj (F (k-i) / (w i : ℂ))
  have hm (k : ℤ) : Memℓp (a k) 2 := by
    apply memℓp_gen
    have habs (i : ℤ) : |w i| = w i := abs_of_pos (hw i)
    simpa [a, norm_div, habs] using ht k
  let u (k : ℤ) : Scalars := ⟨a k, hm k⟩
  refine ⟨u, fun _ _ => rfl, fun x => forall_congr' fun k => ?_⟩
  have hs : HasSum (fun i => F (k-i) * (x i / (w i : ℂ))) (inner ℂ (u k) x) := by
    refine (lp.hasSum_inner (𝕜 := ℂ) (u k) x).congr_fun fun i => ?_
    change _ = inner ℂ (conj (F (k-i) / (w i : ℂ))) (x i)
    rw [RCLike.inner_apply, starRingEnd_self_apply]
    simp only [div_eq_mul_inv]
    ac_rfl
  exact ⟨fun h => h ▸ hs, fun h => hs.unique h⟩

/-- A nonzero member gives nontriviality. A nonzero coefficient of F excludes
the point mass at zero, proving that the subspace is proper. -/
theorem kills_space (hw : ∀ i, 0 < w i) (ho : Ordinary w T R) (ht : Testable w F)
    (hf : ∃ i, F i ≠ 0) (hb : ∃ b : Scalars, b ≠ 0 ∧ Kills w F b) :
    ∃ M : Submodule ℂ Scalars, IsClosed (M : Set Scalars) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    (∀ x ∈ M, T x ∈ M) ∧ (∀ x ∈ M, R x ∈ M) ∧ ∀ x : Scalars, x ∈ M ↔ Kills w F x := by
  obtain ⟨u,hu,he⟩ := test_vectors hw ht
  let M : Submodule ℂ Scalars :=
    { carrier := {x | ∀ k, inner ℂ (u k) x = 0}
      zero_mem' := fun _ => inner_zero_right _
      add_mem' := fun hx hy k => by rw [inner_add_right, hx k, hy k, add_zero]
      smul_mem' := fun c _ hx k => by rw [inner_smul_right, hx k, mul_zero] }
  refine ⟨M, ?_, ?_, ?_, fun x hx => (he _).mpr (((he x).mp hx).forward hw ho),
    fun x hx => (he _).mpr (((he x).mp hx).backward hw ho), he⟩
  · change IsClosed {x : Scalars | ∀ k, inner ℂ (u k) x = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.inner continuous_id)
      continuous_const
  · obtain ⟨b,hb,hk⟩ := hb
    have hmem : b ∈ M := (he b).mpr hk
    intro h
    exact hb (by simpa [h] using hmem)
  · obtain ⟨k,hk⟩ := hf
    intro h
    have hmem : (lp.single 2 0 1 : Scalars) ∈ M := by rw [h]; exact Submodule.mem_top
    have hz : inner ℂ (u k) (lp.single 2 0 1) = 0 := hmem k
    rw [lp.inner_single_right, hu, sub_zero, RCLike.inner_apply,
      starRingEnd_self_apply, one_mul] at hz
    exact div_ne_zero hk (by exact_mod_cast (hw 0).ne') hz

end IBWS.Interp
