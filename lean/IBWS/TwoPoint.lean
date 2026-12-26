module

public import IBWS.Multiplier
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# The two levels of the weight

The upper level set of a real multiplier gives an orthogonal projection.
When both levels have positive measure we obtain exact norms by testing on
eigenvectors in the corresponding level sets.
-/

noncomputable section
open MeasureTheory

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- The projections, weights and inverse weights on a single Hilbert fibre. -/
structure TwoPointData (a : ℤ → α → ℝ) (P A B : ℤ → H₂ μ →L[ℂ] H₂ μ) : Prop where
  proj : ∀ n : ℤ, P n ≠ 0 ∧ P n ≠ 1 ∧ P n ∘L P n = P n ∧
    ∀ v w : H₂ μ, inner ℂ (P n v) w = inner ℂ v (P n w)
  pcomm : ∀ m n : ℤ, P m ∘L P n = P n ∘L P m
  formula : ∀ (n : ℤ) (v : H₂ μ), A n v = P n v + (65536 : ℂ)⁻¹ • (v - P n v)
  acomm : ∀ m n : ℤ, A m ∘L A n = A n ∘L A m
  mult : ∀ i, IsMult (A i) (a i)
  invMult : ∀ i, IsMult (B i) (fun x => (a i x)⁻¹)
  pMult : ∀ i, IsMult (P i) (fun x => if a i x = 1 then 1 else 0)
  normA : ∀ i, ‖A i‖ = 1
  normB : ∀ i, ‖B i‖ = 65536
  ba : ∀ i, B i ∘L A i = 1
  ab : ∀ i, A i ∘L B i = 1
  inverse : ∀ i v, B i v = P i v + (65536 : ℂ) • (v - P i v)
  bounds : ∀ i v, (65536 : ℝ)⁻¹ * ‖v‖^2 ≤ (inner ℂ (A i v) v).re ∧
    (inner ℂ (A i v) v).re ≤ ‖v‖^2
  symm : ∀ i v w, inner ℂ (A i v) w = inner ℂ v (A i w)

private theorem mult_split {P A : H₂ μ →L[ℂ] H₂ μ} {p a : α → ℝ}
    (hp : IsMult P p) (ha : IsMult A a) (c : ℂ)
    (hc : ∀ x, (a x : ℂ) = (p x : ℂ) + c * (1 - (p x : ℂ))) (v : H₂ μ) :
    A v = P v + c • (v - P v) := by
  apply Lp.ext
  filter_upwards [ha v, hp v, Lp.coeFn_add (P v) (c • (v - P v)),
    Lp.coeFn_smul c (v - P v), Lp.coeFn_sub v (P v)] with x ha' hp' hadd hsm hsub
  simp only [ha', hadd, Pi.add_apply, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hp',
    smul_eq_mul, hc x]
  ring

namespace TwoPointData

variable {a : ℤ → α → ℝ} {P A B : ℤ → H₂ μ →L[ℂ] H₂ μ}

theorem positive (h : TwoPointData a P A B) (i : ℤ) : (A i).IsPositive :=
  ⟨h.symm i, fun v => (mul_nonneg (by norm_num : (0 : ℝ) ≤ 65536⁻¹)
    (sq_nonneg ‖v‖)).trans (h.bounds i v).1⟩

/-- The two uniform bounds in the Loewner order. -/
theorem orderBounds (h : TwoPointData a P A B) (i : ℤ) :
    (65536 : ℂ)⁻¹ • (1 : H₂ μ →L[ℂ] H₂ μ) ≤ A i ∧ A i ≤ 1 := by
  let l : ℝ := (65536 : ℝ)⁻¹
  have hc : (65536 : ℂ)⁻¹ = (l : ℂ) := by norm_num [l]
  rw [hc, ContinuousLinearMap.le_def, ContinuousLinearMap.le_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro v w
    change inner ℂ (A i v - ((l : ℂ) • v)) w =
      inner ℂ v (A i w - ((l : ℂ) • w))
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, h.symm]
  · intro v
    change 0 ≤ RCLike.re (inner ℂ (A i v - ((l : ℂ) • v)) v)
    rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal,
      show RCLike.re ((l : ℂ) * inner ℂ v v) = l * RCLike.re (inner ℂ v v) from
        RCLike.re_ofReal_mul _ _, inner_self_eq_norm_sq, sub_nonneg]
    exact (h.bounds i v).1
  · intro v w
    change inner ℂ (v - A i v) w = inner ℂ v (w - A i w)
    rw [inner_sub_left, inner_sub_right, h.symm]
  · intro v
    change 0 ≤ RCLike.re (inner ℂ (v - A i v) v)
    rw [inner_sub_left, map_sub, inner_self_eq_norm_sq, sub_nonneg]
    exact (h.bounds i v).2

end TwoPointData

variable [IsProbabilityMeasure μ]

private theorem projection_of_levels {P : H₂ μ →L[ℂ] H₂ μ} {p : α → ℝ}
    (hp : IsMult P p) (hm : Measurable p) (hv : ∀ x, p x = 1 ∨ p x = 0)
    (h1 : 0 < μ {x | p x = 1}) (h0 : 0 < μ {x | p x = 0}) :
    P ≠ 0 ∧ P ≠ 1 ∧ P ∘L P = P ∧ ∀ v w, inner ℂ (P v) w = inner ℂ v (P w) := by
  refine ⟨?_, ?_, ?_, mult_symm hp⟩
  · obtain ⟨v, hv, hv'⟩ := mult_eigen hp hm h1
    intro h
    apply hv
    simpa [h] using hv'.symm
  · obtain ⟨v, hv, hv'⟩ := mult_eigen hp hm h0
    intro h
    apply hv
    simpa [h] using hv'
  · have hsq : (fun x => p x * p x) = p := by
      funext x
      rcases hv x with h | h <;> simp [h]
    have hm' := mult_comp hp hp
    rw [hsq] at hm'
    exact mult_ext hm' hp

/-- Realize measurable two-level functions as nontrivial projection weights,
including the simultaneous formulas for their bounded inverses. -/
theorem twoPointData (a : ℤ → α → ℝ) (hm : ∀ i, Measurable (a i))
    (hv : ∀ i x, a i x = 1 ∨ a i x = (65536 : ℝ)⁻¹)
    (h1 : ∀ i, 0 < μ {x | a i x = 1}) (h2 : ∀ i, 0 < μ {x | a i x = (65536 : ℝ)⁻¹}) :
    ∃ P A B, TwoPointData (μ := μ) a P A B := by
  let p : ℤ → α → ℝ := fun i x => if a i x = 1 then 1 else 0
  have pm (i : ℤ) : Measurable (p i) :=
    Measurable.ite (measurableSet_eq_fun (hm i) measurable_const) measurable_const measurable_const
  have pb (i : ℤ) (x : α) : |p i x| ≤ 1 := by
    unfold p
    split <;> norm_num
  have av (i : ℤ) (x : α) : (65536 : ℝ)⁻¹ ≤ a i x ∧ a i x ≤ 1 := by
    rcases hv i x with h | h <;> norm_num [h]
  have ab (i : ℤ) (x : α) : |a i x| ≤ 1 := by
    rcases hv i x with h | h <;> norm_num [h]
  have bb (i : ℤ) (x : α) : |(a i x)⁻¹| ≤ 65536 := by
    rcases hv i x with h | h <;> norm_num [h]
  choose P _ hP using fun i => exists_mult (μ := μ) (p i) 1 (pm i) zero_le_one (pb i)
  choose A nA hA using fun i => exists_mult (μ := μ) (a i) 1 (hm i) zero_le_one (ab i)
  choose B nB hB using fun i => exists_mult (μ := μ) (fun x => (a i x)⁻¹) 65536
    (hm i).inv (by norm_num) (bb i)
  have ba (i : ℤ) : B i ∘L A i = 1 := by
    apply mult_ext (mult_comp (hB i) (hA i))
    intro v
    filter_upwards with x
    have hx : a i x ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (av i x).1)
    simp [hx]
  refine ⟨P, A, B, ?_, fun m n => mult_comm (hP m) (hP n), ?_,
    fun m n => mult_comm (hA m) (hA n), hA, hB, hP, ?_, ?_, ba,
    fun i => (mult_comm (hA i) (hB i)).trans (ba i), ?_, ?_, fun i => mult_symm (hA i)⟩
  · intro i
    apply projection_of_levels (hP i) (pm i)
    · intro x
      unfold p
      split <;> simp
    · apply lt_of_lt_of_le (h1 i) (measure_mono _)
      intro x hx
      change a i x = 1 at hx
      simp [p, hx]
    · apply lt_of_lt_of_le (h2 i) (measure_mono _)
      intro x hx
      change a i x = (65536 : ℝ)⁻¹ at hx
      norm_num [p, hx]
  · intro i
    refine mult_split (hP i) (hA i) _ ?_
    intro x
    rcases hv i x with h | h <;> norm_num [p, h]
  · intro i
    refine le_antisymm (nA i) ?_
    simpa using mult_eigen_le_norm (hA i) (hm i) (h1 i)
  · intro i
    refine le_antisymm (nB i) ?_
    have hB' : 0 < μ {x | (a i x)⁻¹ = 65536} := by
      apply lt_of_lt_of_le (h2 i) (measure_mono _)
      intro x hx
      change a i x = (65536 : ℝ)⁻¹ at hx
      simp [hx]
    simpa using mult_eigen_le_norm (hB i) (hm i).inv hB'
  · intro i
    refine mult_split (hP i) (hB i) _ ?_
    intro x
    rcases hv i x with h | h <;> norm_num [p, h]
  · intro i v
    simpa only [one_mul] using mult_bounds (hA i) (av i) v

end IBWS
