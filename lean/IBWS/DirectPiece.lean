module

public import IBWS.DirectSpec

@[expose] public section

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

/-- The degree k coefficient retains precisely the indices from -N through p + L. -/
private theorem cauchy_cut_tsum (F b : ℤ → ℂ) (N L k : ℕ) (p : ℤ)
    (hp : p = (k : ℤ) - L - N) :
    cauchy (cut F N) (cut b L) k =
      ∑' i : ℤ, if -(N : ℤ) ≤ i ∧ i ≤ p + L then F i * b (p-i) else 0 := by
  let shift : ℕ → ℤ := fun n => (n : ℤ) - N
  have hinj : Function.Injective shift := by
    intro n m h
    dsimp [shift] at h
    omega
  rw [tsum_eq_sum (s := (Finset.range (k+1)).image shift)]
  · rw [Finset.sum_image hinj.injOn, cauchy]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    dsimp [cut, shift]
    rw [ite_eq_left (by omega), show ((k - n : ℕ) : ℤ) - L = p - ((n : ℤ) - N) by omega]
  · intro i hi
    refine ite_eq_right (fun h => hi (Finset.mem_image.mpr ?_))
    exact ⟨(i + N).toNat, Finset.mem_range.mpr (by omega), by dsimp [shift]; omega⟩

/-- A weight estimate on either side of the truncation bounds the Cauchy coefficient. -/
theorem piece_bound {u v : ℤ → ℝ} {F b : ℤ → ℂ} {N L : ℕ} {z : ℂ} {C E η : ℝ}
    (hc : 0 < C) (hw : WeightedBound u v F b C) (hz : Vanish F b)
    (hp : Piece u v N L z E η) (k : ℕ) :
    ‖cauchy (cut F N) (cut b L) k‖ ≤
      C * exp (E - η * |(k : ℝ) - L| - log ‖z‖ * ((k : ℝ) - L)) := by
  let j : ℤ := (k : ℤ) - L
  let p : ℤ := j - N
  let D := E - η * |(j : ℝ)| - log ‖z‖ * j
  have hpos (i : ℤ) : 0 ≤ ‖F i‖ * wt u i * (‖b (p-i)‖ / wt v (i-p)) := by
    unfold wt
    positivity
  have hterm (i : ℤ) (hi : v (i-p) - u i + log ‖z‖ * j ≤ E - η * |(j : ℝ)|) :
      ‖F i * b (p-i)‖ ≤ ‖F i‖ * wt u i * (‖b (p-i)‖ / wt v (i-p)) * exp D := by
    have hratio : wt v (i-p) / wt u i ≤ exp D := by
      rw [wt, wt, ← exp_sub, exp_le_exp]
      exact le_sub_iff_add_le.mpr hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio (hpos i))
    rw [norm_mul]
    apply le_of_eq
    unfold wt
    field_simp
  rw [cauchy_cut_tsum F b N L k p rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show exp D ≤ _ by simp [D, j]) hc.le)
  refine IBWS.cut_sum_le (fun i => -(N : ℤ) ≤ i ∧ i ≤ p + L)
    (hz p) hpos (hw p).1 (hw p).2 (exp_pos D).le ?_
  rcases hp j (by omega) with h | h
  · exact Or.inl fun i hi => hterm i (h i hi.1 hi.2)
  · exact Or.inr fun i hi => hterm i (h i (by omega))

end IBWS.Interp.Direct
