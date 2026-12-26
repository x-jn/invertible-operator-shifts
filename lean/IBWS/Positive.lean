module

public import IBWS.Multiplier
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Uniformly positive contractive multiplication weights

All estimates are on the same fibre. A better pointwise lower bound on any
single weight improves its norm distance from the identity.
-/

noncomputable section
open MeasureTheory

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- A commuting family of positive contractions with a common lower bound,
its pointwise inverse family, and the resulting operator bounds. -/
structure PositiveData (a : ℤ → α → ℝ) (l : ℝ) (A B : ℤ → H₂ μ →L[ℂ] H₂ μ) : Prop where
  mult : ∀ i, IsMult (A i) (a i)
  invMult : ∀ i, IsMult (B i) (fun x => (a i x)⁻¹)
  ba : ∀ i, B i ∘L A i = 1
  ab : ∀ i, A i ∘L B i = 1
  normA : ∀ i, ‖A i‖ ≤ 1
  normB : ∀ i, ‖B i‖ ≤ l⁻¹
  dist : ∀ i (r : ℝ), r ≤ 1 → (∀ x, r ≤ a i x) → ‖A i - 1‖ ≤ 1 - r
  comm : ∀ m n, A m ∘L A n = A n ∘L A m
  pos : ∀ i, (A i).IsPositive ∧ (l : ℂ) • (1 : H₂ μ →L[ℂ] H₂ μ) ≤ A i ∧ A i ≤ 1

namespace IsMult

variable {A B : H₂ μ →L[ℂ] H₂ μ} {a b : α → ℝ}

theorem sub (hA : IsMult A a) (hB : IsMult B b) :
    IsMult (A - B) (fun x => a x - b x) := by
  intro v
  filter_upwards [hA v, hB v, Lp.coeFn_sub (A v) (B v)] with x ha hb hx
  change (A v - B v) x = ((a x - b x : ℝ) : ℂ) * v x
  rw [hx, Pi.sub_apply, ha, hb, Complex.ofReal_sub, sub_mul]

theorem one : IsMult (1 : H₂ μ →L[ℂ] H₂ μ) (fun _ => 1) := by
  intro v
  filter_upwards with x
  simp

theorem const (c : ℝ) : IsMult ((c : ℂ) • (1 : H₂ μ →L[ℂ] H₂ μ)) (fun _ => c) := by
  intro v
  filter_upwards [Lp.coeFn_smul (c : ℂ) v] with x hx
  exact hx

theorem positive (hA : IsMult A a) {u : ℝ} (hb : ∀ x, 0 ≤ a x ∧ a x ≤ u) :
    A.IsPositive := by
  refine ⟨mult_symm hA, fun v => ?_⟩
  change 0 ≤ (inner ℂ (A v) v).re
  simpa only [zero_mul] using (mult_bounds hA hb v).1

end IsMult

/-- Realize a measurable family with values in `[l,1]` by operators on L². -/
theorem positiveData (a : ℤ → α → ℝ) (l : ℝ) (hl : 0 < l)
    (hm : ∀ i, Measurable (a i)) (hb : ∀ i x, l ≤ a i x ∧ a i x ≤ 1) :
    ∃ A B, PositiveData (μ := μ) a l A B := by
  have ha (i : ℤ) (x : α) : 0 < a i x := hl.trans_le (hb i x).1
  have ab (i : ℤ) (x : α) : |a i x| ≤ 1 := by
    rw [abs_of_pos (ha i x)]
    exact (hb i x).2
  have bb (i : ℤ) (x : α) : |(a i x)⁻¹| ≤ l⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (ha i x))]
    exact inv_anti₀ hl (hb i x).1
  choose A nA hA using fun i => exists_mult (μ := μ) (a i) 1 (hm i) zero_le_one (ab i)
  choose B nB hB using fun i => exists_mult (μ := μ) (fun x => (a i x)⁻¹) l⁻¹
    (hm i).inv (inv_nonneg.mpr hl.le) (bb i)
  have ba (i : ℤ) : B i ∘L A i = 1 := by
    apply mult_ext (mult_comp (hB i) (hA i))
    intro v
    filter_upwards with x
    simp [(ha i x).ne']
  refine ⟨A, B, hA, hB, ba, fun i => (mult_comm (hA i) (hB i)).trans (ba i), nA, nB, ?_,
    fun m n => mult_comm (hA m) (hA n), ?_⟩
  · intro i r hr h
    apply mult_norm_le (IsMult.sub (hA i) IsMult.one) (sub_nonneg.mpr hr)
    intro x
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hb i x).2)]
    exact sub_le_sub_left (h x) 1
  · intro i
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.le_def]
    refine ⟨IsMult.positive (hA i) (u := 1) (fun x => ⟨(ha i x).le, (hb i x).2⟩), ?_, ?_⟩
    · apply IsMult.positive (IsMult.sub (hA i) (IsMult.const l)) (u := 1 - l)
      exact fun x => ⟨sub_nonneg.mpr (hb i x).1, sub_le_sub (hb i x).2 le_rfl⟩
    · apply IsMult.positive (IsMult.sub IsMult.one (hA i)) (u := 1 - l)
      exact fun x => ⟨sub_nonneg.mpr (hb i x).2, sub_le_sub_left (hb i x).1 1⟩

end IBWS
