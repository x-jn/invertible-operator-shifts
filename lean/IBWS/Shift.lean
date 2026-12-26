module

public import IBWS.Spec
public import Mathlib.Analysis.Normed.Lp.lpSpace

@[expose] public section

/-! # Bounded bilateral shifts on the full Hilbert sum

The input index in the basic construction is `i + p`. The right shift therefore
uses `p = -1`, with the weight indexed by the input coordinate.
-/

noncomputable section
open scoped ENNReal
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
/-- Translation of an integer-indexed sequence preserves its norm. -/
private theorem translate_seq (x : Seq H) (p : ℤ) :
    ∃ y : Seq H, ‖y‖ = ‖x‖ ∧ ∀ i, y i = x (i+p) := by
  have h₂ : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (Equiv.addRight p).summable_iff.mpr (x.memℓp.summable h₂)
  let y : Seq H := ⟨fun i => x (i+p), memℓp_gen hs⟩
  refine ⟨y, ?_, fun _ => rfl⟩
  rw [lp.norm_eq_tsum_rpow h₂ y, lp.norm_eq_tsum_rpow h₂ x]
  exact congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
    ((Equiv.addRight p).tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal))

/-- A sequence of operators with a common norm bound acts after any fixed
translation on the full sum. No density extension is needed. -/
theorem exists_reindex (A : ℤ → H →L[ℂ] H) (p : ℤ) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ i, ‖A i‖ ≤ M) :
    ∃ T : Seq H →L[ℂ] Seq H, ‖T‖ ≤ M ∧
      ∀ (x : Seq H) (i : ℤ), T x i = A i (x (i+p)) := by
  have dom (x : Seq H) : ∃ y : Seq H, ‖y‖ = M * ‖x‖ ∧
      ∀ i : ℤ, ‖A i (x (i+p))‖ ≤ ‖y i‖ := by
    obtain ⟨z, hz, hzi⟩ := translate_seq x p
    refine ⟨(M : ℂ) • z, ?_, fun i => ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM, hz]
    · change ‖A i (x (i+p))‖ ≤ ‖(M : ℂ) • z i‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM, hzi]
      exact (A i).le_of_opNorm_le (h i) _
  have mem (x : Seq H) : Memℓp (fun i => A i (x (i+p))) 2 := by
    obtain ⟨y, _, hy⟩ := dom x
    exact y.memℓp.mono' hy
  let S : Seq H →ₗ[ℂ] Seq H :=
    { toFun := fun x => ⟨fun i => A i (x (i+p)), mem x⟩
      map_add' := fun x y => lp.ext <| funext fun i => (A i).map_add (x (i+p)) (y (i+p))
      map_smul' := fun c x => lp.ext <| funext fun i => (A i).map_smul c (x (i+p)) }
  have hS (x : Seq H) : ‖S x‖ ≤ M * ‖x‖ := by
    obtain ⟨y, hy, hyi⟩ := dom x
    rw [← hy]
    exact lp.norm_mono (by norm_num) hyi
  exact ⟨S.mkContinuous M hS, S.mkContinuous_norm_le hM hS, fun _ _ => rfl⟩

/-- Reusable estimate for a bounded operator specified by its coordinates. -/
theorem norm_reindex_le (T : Seq H →L[ℂ] Seq H) (A : ℤ → H →L[ℂ] H)
    (p : ℤ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, ‖A i‖ ≤ M)
    (hT : ∀ (x : Seq H) (i : ℤ), T x i = A i (x (i+p))) : ‖T‖ ≤ M := by
  obtain ⟨S, hS, he⟩ := exists_reindex A p M hM h
  have e : T = S := ContinuousLinearMap.ext fun x =>
    lp.ext <| funext fun i => (hT x i).trans (he x i).symm
  exact e ▸ hS

/-- Uniformly bounded weights give the same norm bound on the right shift. -/
theorem norm_shift_le (T : Seq H →L[ℂ] Seq H) (A : ℤ → H →L[ℂ] H)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, ‖A i‖ ≤ M)
    (hT : ∀ (x : Seq H) (i : ℤ), T x (i+1) = A i (x i)) : ‖T‖ ≤ M := by
  apply norm_reindex_le T (fun i => A (i-1)) (-1) M hM (fun i => h (i-1))
  intro x i
  rw [← sub_eq_add_neg]
  simpa only [sub_add_cancel] using hT x (i-1)

/-- Testing a single coordinate gives a lower bound on the global operator norm. -/
theorem norm_block_le (T : Seq H →L[ℂ] Seq H) (A : H →L[ℂ] H) (i j : ℤ)
    (h : ∀ x : Seq H, T x j = A (x i)) : ‖A‖ ≤ ‖T‖ := by
  refine A.opNorm_le_bound T.opNorm_nonneg fun v => ?_
  let x : Seq H := lp.single 2 i v
  have hi : x i = v := lp.single_apply_self _ _ _
  have hn : ‖x‖ = ‖v‖ := lp.norm_single (by norm_num) _ _
  calc
    ‖A v‖ = ‖T x j‖ := by rw [h, hi]
    _ ≤ ‖T x‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ = ‖T‖ * ‖v‖ := by rw [hn]

/-- A bilateral shift and its inverse, with upper and lower norm estimates. -/
theorem exists_shift (A B : ℤ → H →L[ℂ] H) (M N : ℝ)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : ∀ i, ‖A i‖ ≤ M) (hB : ∀ i, ‖B i‖ ≤ N)
    (hBA : ∀ i, B i ∘L A i = 1) (hAB : ∀ i, A i ∘L B i = 1) :
    ∃ T R : Seq H →L[ℂ] Seq H,
      (∀ (x : Seq H) (i : ℤ), T x (i+1) = A i (x i)) ∧
      (∀ (x : Seq H) (i : ℤ), R x i = B i (x (i+1))) ∧
      R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ M ∧ ‖R‖ ≤ N ∧
      (∀ i, ‖A i‖ ≤ ‖T‖) ∧ ∀ i, ‖B i‖ ≤ ‖R‖ := by
  obtain ⟨T, hT, hT'⟩ := exists_reindex (fun i => A (i-1)) (-1) M hM (fun i => hA (i-1))
  obtain ⟨R, hR, hR'⟩ := exists_reindex B 1 N hN hB
  have hT₁ (x : Seq H) (i : ℤ) : T x (i+1) = A i (x i) := by
    rw [hT', add_sub_cancel_right, ← sub_eq_add_neg, add_sub_cancel_right]
  refine ⟨T, R, hT₁, hR', ?_, ?_, hT, hR,
    fun i => norm_block_le T (A i) i (i+1) (fun x => hT₁ x i),
    fun i => norm_block_le R (B i) (i+1) i (fun x => hR' x i)⟩
  · refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
    change R (T x) i = x i
    rw [hR', hT₁, ← ContinuousLinearMap.comp_apply, hBA]
    rfl
  · refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun i => ?_
    change T (R x) i = x i
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
    rw [hT₁, hR', ← ContinuousLinearMap.comp_apply, hAB]
    rfl

end IBWS
