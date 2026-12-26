module

public import IBWS.EdgesB

@[expose] public section

/-! # Centre the logarithmic weights on one crossing

The drift cancels on the chosen block. Comparing a radial sum with the
affine function extending that block all the way to the origin costs at most
four times the initial radius. For the global estimate a clipped linear
correction accounts for the central edges once, even across the origin.
-/

noncomputable section
namespace IBWS

variable {ε : ℝ}

/-- Extend the slope of block j back to radius zero. -/
private theorem radial_error (hε : 0 < ε) (hε1 : ε ≤ 1) (x : X) (j : ℕ)
    (d : ℝ) (hd : |d| ≤ 1) (n : ℕ) (hn : n ≤ edgeB (j+1)) :
    |radialB ε x d n - (n : ℝ) * (cB ε j * ((sigma j x : ℝ) + d))| ≤
      4 * (edgeB j : ℝ) := by
  have hσ : |(sigma j x : ℝ)| = 1 := by
    rcases sigma_cases j x with h | h <;> simp [h]
  have hs : |cB ε j * ((sigma j x : ℝ) + d)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (cB_pos hε j)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((cB_le ε j).trans hε1)).trans ?_
    exact (abs_add_le _ _).trans (by linarith)
  have hprefix (k : ℕ) (hk : k ≤ edgeB j) :
      |radialB ε x d k - (k : ℝ) * (cB ε j * ((sigma j x : ℝ) + d))| ≤
        4 * (edgeB j : ℝ) := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    have hk' : (k:ℝ) ≤ edgeB j := by exact_mod_cast hk
    linarith only [radialB_bound hε hε1 x d hd k, hk',
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)]
  rcases le_total n (edgeB j) with h | h
  · exact hprefix n h
  rw [radialB_in_block ε x d h hn]
  convert hprefix _ le_rfl using 2
  ring

private theorem drift_abs (i : ℤ) : |(if 0 ≤ i then -1 else 1 : ℝ)| ≤ 1 := by
  split <;> simp

/-- After centring, the outward slope on either side is c times the sign. -/
theorem centerB_error (hε : 0 < ε) (hε1 : ε ≤ 1) (x : X) (j : ℕ)
    (i : ℤ) (hi : |i| ≤ (edgeB (j+1) : ℤ)) :
    |center (logB ε x) (cB ε j) i - cB ε j * |(i:ℝ)| * sigma j x| ≤
      4 * (edgeB j : ℝ) := by
  rw [Int.abs_eq_natAbs] at hi
  have h := radial_error hε hε1 x j _ (drift_abs i) i.natAbs (by omega)
  rw [Nat.cast_natAbs, Int.cast_abs] at h
  unfold center logB
  convert h using 2
  by_cases h0 : 0 ≤ i
  · rw [ite_eq_left h0, abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ i)]
    ring
  · rw [ite_eq_right h0, abs_of_neg (by exact_mod_cast lt_of_not_ge h0 : (i : ℝ) < 0)]
    ring

/-- A clipped coordinate for counting exactly the edges in the central part. -/
private def clip (L : ℕ) (i : ℤ) : ℤ := min (L : ℤ) (max (-(L : ℤ)) i)

private theorem clip_step (L : ℕ) (i : ℤ) (hi : radiusB i < L) :
    clip L (i+1) = clip L i + 1 := by
  unfold radiusB at hi
  unfold clip
  split at hi <;> omega

private theorem corrected_mono (hε : 0 < ε) (hε1 : ε ≤ 1) (x : X) (j : ℕ) :
    Monotone (fun i : ℤ => logB ε x i + 2 * cB ε j * i + 2 * clip (edgeB j) i) := by
  apply monotone_int_of_le_succ
  intro i
  simp only [Int.cast_add, Int.cast_one]
  have h := (logB_step_bound hε x i).1
  rcases lt_or_ge (radiusB i) (edgeB j) with hi | hi
  · rw [clip_step _ i hi, Int.cast_add, Int.cast_one]
    have hi' : costB ε (radiusB i) ≤ 1 := (cB_le ε _).trans hε1
    linarith only [h, hi', cB_pos hε j]
  · have hi' : costB ε (radiusB i) ≤ cB ε j := cB_anti ε (le_block edgeB_strict hi)
    have hclip : (clip (edgeB j) i : ℝ) ≤ clip (edgeB j) (i+1) := by
      exact_mod_cast (show clip (edgeB j) i ≤ clip (edgeB j) (i+1) by unfold clip; omega)
    linarith only [h, hi', hclip]

/-- The error is independent of the displacement between the two indices. -/
theorem centerB_lip (hε : 0 < ε) (hε1 : ε ≤ 1) (x : X) (j : ℕ) (i t : ℤ) :
    center (logB ε x) (cB ε j) i - center (logB ε x) (cB ε j) t ≤
      cB ε j * |((i-t:ℤ):ℝ)| + 6 * (edgeB j : ℝ) := by
  unfold center
  rw [Int.cast_sub]
  have hL := Nat.cast_nonneg (α := ℝ) (edgeB j)
  rcases le_total i t with hit | hti
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hit))]
    have hi : -(edgeB j : ℝ) ≤ clip (edgeB j) i := by
      exact_mod_cast (show -(edgeB j : ℤ) ≤ clip (edgeB j) i by unfold clip; omega)
    have ht : (clip (edgeB j) t : ℝ) ≤ edgeB j := by
      exact_mod_cast (show clip (edgeB j) t ≤ (edgeB j : ℤ) from min_le_left _ _)
    have hm := corrected_mono hε hε1 x j hit
    dsimp only at hm
    linarith only [hm, hi, ht, hL]
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hti))]
    linarith only [logB_anti hε x hti, hL]

/-- The gap at the end of the crossing persists on both tails. -/
private theorem centerB_gap (hε : 0 < ε) (hε1 : ε ≤ 1) {x y : X} {j : ℕ}
    (hx : sigma j x = 1) (hy : sigma j y = -1)
    (ht : ∀ k ≥ j, sigma k y ≤ sigma k x)
    (i : ℤ) (hi : (edgeB (j+1):ℤ) ≤ |i|) :
    2 * cB ε j * edgeB (j+1) - 8 * edgeB j ≤
      center (logB ε x) (cB ε j) i - center (logB ε y) (cB ε j) i := by
  rw [Int.abs_eq_natAbs] at hi
  have h := radialB_gap hε (if 0 ≤ i then -1 else 1) ht (edgeB_strict (Nat.lt_succ_self j)).le
    (show edgeB (j+1) ≤ i.natAbs by omega)
  have h₁ := (abs_le.mp (radial_error hε hε1 x j _ (drift_abs i) _ le_rfl)).1
  have h₂ := (abs_le.mp (radial_error hε hε1 y j _ (drift_abs i) _ le_rfl)).2
  rw [hx, Int.cast_one] at h₁
  rw [hy, Int.cast_neg, Int.cast_one] at h₂
  unfold center logB
  linarith only [h, h₁, h₂]

theorem crossingB (hε : 0 < ε) (hε1 : ε ≤ 1) {x y : X} {m : ℕ}
    (hl : Late x y m) : CrossingB ε (logB ε x) (logB ε y) := by
  intro N
  obtain ⟨J,hJ⟩ := sigma_tail m
  obtain ⟨j,hj,hx,hy⟩ := sigma_cross hl (max J N)
  have ht : ∀ k ≥ j, sigma k y ≤ sigma k x :=
    fun k hk => hJ x y hl k (((le_max_left _ _).trans hj).trans hk)
  refine ⟨j, (le_max_right _ _).trans hj, ?_, ?_, centerB_gap hε hε1 hx hy ht,
    centerB_lip hε hε1 x j, centerB_lip hε hε1 y j⟩
  · intro i hi
    have h := (abs_le.mp (centerB_error hε hε1 x j i hi)).1
    rw [hx, Int.cast_one, mul_one] at h
    linarith
  · intro i hi
    have h := (abs_le.mp (centerB_error hε hε1 y j i hi)).2
    rw [hy, Int.cast_neg, Int.cast_one, mul_neg_one] at h
    linarith

end IBWS
