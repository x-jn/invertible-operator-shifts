module

public import IBWS.Products
public import IBWS.ConstructionA

@[expose] public section

/-! # Diagonal compression of the commutant

The diagonal recursion holds on the full copy of the fibre at each
coordinate. Invertibility propagates it in both integer directions.
-/

noncomputable section
namespace IBWS

variable {P A B : ℤ → FibreOp} {T R : ShiftOp} {W V : ℤ → FibreOp}

/-- Input at coordinate `j`, output read at coordinate `i`. -/
def blockOp (D : ShiftOp) (i j : ℤ) : FibreOp :=
  lp.evalCLM ℂ (fun _ : ℤ => Fibre) 2 i ∘L D ∘L
    lp.singleContinuousLinearMap ℂ (fun _ : ℤ => Fibre) 2 j

theorem blockOp_apply (D : ShiftOp) (i j : ℤ) (v : Fibre) :
    blockOp D i j v = D (lp.single 2 j v) i := rfl

theorem blockOp_compact {D : ShiftOp} (hd : IsCompactOperator D) (i j : ℤ) :
    IsCompactOperator (blockOp D i j) :=
  (hd.comp_clm (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => Fibre) 2 j)).clm_comp
    (lp.evalCLM ℂ (fun _ : ℤ => Fibre) 2 i)

theorem blockOp_norm_le (D : ShiftOp) (i j : ℤ) : ‖blockOp D i j‖ ≤ ‖D‖ := by
  refine (blockOp D i j).opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [blockOp_apply]
  refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ((D.le_opNorm _).trans ?_)
  rw [lp.norm_single (by norm_num)]

private theorem shift_single (hs : SystemA P A B T R) (i : ℤ) (v : Fibre) :
    T (lp.single 2 i v) = lp.single 2 (i+1) (A i v) := by
  apply lp.ext
  funext j
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1, by omega⟩
  rw [hs.right]
  by_cases hk : k = i
  · subst k
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hk, map_zero, lp.single_apply_ne _ _ _ (by omega)]

theorem blockOp_step (hs : SystemA P A B T R) (D : ShiftOp)
    (hd : D ∘L T = T ∘L D) (i j : ℤ) (v : Fibre) :
    blockOp D (i+1) (j+1) (A j v) = A i (blockOp D i j v) := by
  rw [blockOp_apply, ← shift_single hs j v, ← ContinuousLinearMap.comp_apply, hd,
    ContinuousLinearMap.comp_apply, hs.right, blockOp_apply]

/-- The conjugating products on the diagonal are determined by the shift. -/
theorem diagonal (h : ProductsA W V) (hs : SystemA P A B T R) (D : ShiftOp)
    (hd : D ∘L T = T ∘L D) (i : ℤ) :
    blockOp D i i = W i ∘L blockOp D 0 0 ∘L V i := by
  have inj (j : ℤ) : Function.Injective (A j) := by
    have hl : Function.LeftInverse (B j) (A j) := by
      intro v
      rw [← ContinuousLinearMap.comp_apply, hs.ba]
      rfl
    exact hl.injective
  have transport (v : Fibre) (k : ℤ) :
      blockOp D k k (W k v) = W k (blockOp D 0 0 v) := by
    have step (j : ℤ) :
        blockOp D (j+1) (j+1) (W (j+1) v) = W (j+1) (blockOp D 0 0 v) ↔
        blockOp D j j (W j v) = W j (blockOp D 0 0 v) := by
      rw [h.succ hs j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        blockOp_step hs D hd]
      exact (inj j).eq_iff
    induction k using Int.induction_on with
    | zero => rw [h.w0]; rfl
    | succ n ih => exact (step n).mpr ih
    | pred n ih => exact (step (-(n:ℤ)-1)).mp (by simpa using ih)
  apply ContinuousLinearMap.ext
  intro v
  change blockOp D i i v = W i (blockOp D 0 0 (V i v))
  rw [← transport (V i v) i, ← ContinuousLinearMap.comp_apply (W i), h.wv]
  rfl

/-- The common conjugation bound at the origin is at most the operator norm. -/
theorem block_zero_mem (h : ProductsA W V) (hs : SystemA P A B T R) (D : ShiftOp)
    (hd : D ∘L T = T ∘L D) : blockOp D 0 0 ∈ FibreAlgebra W V := by
  refine ⟨‖D‖, fun i => ?_⟩
  rw [← diagonal h hs D hd]
  exact blockOp_norm_le D i i

end IBWS
