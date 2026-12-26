module

public import IBWS.CrossingB
public import IBWS.WeightLimit
public import IBWS.Reduction
public import IBWS.UniquenessB

@[expose] public section

/-! # From the centred inequalities to the transitive commutant -/

namespace IBWS
open Real
variable {ε : ℝ}

theorem wB_pos (ε : ℝ) (x : X) (i : ℤ) : 0 < wB ε x i := exp_pos _

theorem wB_anti (hε : 0 < ε) (x : X) : Antitone (wB ε x) :=
  fun _ _ hij => exp_le_exp.mpr (logB_anti hε x hij)

theorem wB_measurable (ε : ℝ) (i : ℤ) : Measurable (fun x => wB ε x i) :=
  (logB_continuous ε i).rexp.measurable

theorem aB_measurable (ε : ℝ) (i : ℤ) : Measurable (aB ε i) :=
  (wB_measurable ε (i+1)).div (wB_measurable ε i)

theorem aB_radius_bound (hε : 0 < ε) (i : ℤ) (x : X) :
    exp (-2 * costB ε (radiusB i)) ≤ aB ε i x ∧ aB ε i x ≤ 1 := by
  rw [aB, wB, wB, ← exp_sub, exp_le_exp, exp_le_one_iff]
  exact logB_step_bound hε x i

theorem aB_bounds (hε : 0 < ε) (i : ℤ) (x : X) :
    exp (-2 * ε) ≤ aB ε i x ∧ aB ε i x ≤ 1 := by
  obtain ⟨hl,hu⟩ := aB_radius_bound hε i x
  exact ⟨le_trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (cB_le ε _) (by norm_num))) hl,hu⟩

theorem wB_uniform (hε : 0 < ε) : UniformWeights (wB ε) := by
  refine ⟨wB_pos ε, wB_measurable ε, exp (2 * ε), exp_pos _, fun x i => ⟨?_,?_⟩⟩
  · refine (wB_anti hε x (show i ≤ i+1 by omega)).trans ?_
    exact le_mul_of_one_le_left (wB_pos ε x i).le (one_le_exp_iff.mpr (by positivity))
  · rw [wB, wB, ← exp_add, exp_le_exp]
    have h := (logB_step_bound hε x i).1
    have h' : costB ε (radiusB i) ≤ ε := cB_le ε _
    linarith

theorem wB_prefix (hε : 0 < ε) (hε1 : ε ≤ 1) : PrefixBound (wB ε) := by
  intro m
  obtain ⟨J,hJ⟩ := sigma_tail m
  refine ⟨exp (4 * edgeB J), exp_pos _, ?_⟩
  intro x y h i
  rw [wB, wB, ← exp_add, exp_le_exp]
  let d : ℝ := if 0 ≤ i then -1 else 1
  have hd : |d| ≤ 1 := by unfold d; split <;> simp
  have hb (n : ℕ) : radialB ε y d n - radialB ε x d n ≤ 4 * n := by
    have hx := (abs_le.mp (radialB_bound hε hε1 x d hd n)).1
    have hy := (abs_le.mp (radialB_bound hε hε1 y d hd n)).2
    linarith
  change radialB ε y d i.natAbs ≤ 4 * (edgeB J:ℝ) + radialB ε x d i.natAbs
  rcases le_total i.natAbs (edgeB J) with hi | hi
  · have hi' : (i.natAbs:ℝ) ≤ edgeB J := by exact_mod_cast hi
    linarith [hb i.natAbs]
  · have hs := radialB_gap hε d (hJ x y h) le_rfl hi
    linarith [hb (edgeB J)]

theorem separatesB (hε : 0 < ε) (hε1 : ε ≤ 1) {T : V₂ μX →L[ℂ] V₂ μX}
    (hT : Realizes T (wB ε) 1) : Separates T := by
  refine separates_of_unique (wB_uniform hε) hT (wB_prefix hε hε1) ?_
  intro x y m h
  exact uniqueB hε hε1 (logB ε x) (logB ε y) (crossingB hε hε1 h)

end IBWS
