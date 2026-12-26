module

public import IBWS.Alphabet
public import IBWS.Intervals

@[expose] public section

/-!
# The two-point potential

The block labelled `j` has radial endpoints `edgeA j` and `edgeA (j+1)`.
Both halves of the integer axis use the same radial sum. Forward differences
therefore pick up a minus sign on the negative half-axis.
-/

noncomputable section
open Finset
namespace IBWS

def edgeA : ℕ → ℕ
  | 0 => 0
  | j + 1 => 16^(j+1)

theorem edgeA_growth (j : ℕ) : 16 * edgeA j ≤ edgeA (j+1) := by
  cases j with
  | zero => simp [edgeA]
  | succ j => rw [edgeA, edgeA, pow_succ 16 (j + 1), mul_comm]

theorem edgeA_strict : StrictMono edgeA := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hg := edgeA_growth j
  have hp : 0 < edgeA (j+1) := by rw [edgeA]; positivity
  omega

/-- The accumulated sign at radius `n`. Edge labels start at zero. -/
def radialA (x : X) (n : ℕ) : ℤ := ∑ s ∈ range n, sigma (block edgeA_strict s) x

def hA (x : X) (i : ℤ) : ℤ := radialA x i.natAbs

@[simp] theorem radialA_zero (x : X) : radialA x 0 = 0 := by simp [radialA]

@[simp] theorem hA_zero (x : X) : hA x 0 = 0 := by simp [hA]

@[simp] theorem hA_natCast (x : X) (n : ℕ) : hA x (n : ℤ) = radialA x n := by
  simp [hA]

theorem radialA_succ (x : X) (s : ℕ) :
    radialA x (s+1) = radialA x s + sigma (block edgeA_strict s) x :=
  sum_range_succ _ s

theorem continuous_hA (i : ℤ) : Continuous (fun x => hA x i) := by
  unfold hA radialA
  exact continuous_finsetSum _ fun _ _ => continuous_sigma _

theorem measurable_hA (i : ℤ) : Measurable (fun x => hA x i) := by
  unfold hA radialA
  exact Finset.measurable_sum _ fun _ _ => measurable_sigma _

theorem hA_step_nonneg (x : X) {i : ℤ} (hi : 0 ≤ i) :
    hA x (i+1) - hA x i = sigma (block edgeA_strict i.natAbs) x := by
  unfold hA
  rw [show (i + 1).natAbs = i.natAbs + 1 by omega, radialA_succ, add_sub_cancel_left]

theorem hA_step_neg (x : X) {i : ℤ} (hi : i < 0) :
    hA x (i+1) - hA x i = -sigma (block edgeA_strict (i+1).natAbs) x := by
  unfold hA
  rw [show i.natAbs = (i + 1).natAbs + 1 by omega, radialA_succ]
  omega

theorem hA_step (x : X) (i : ℤ) :
    hA x (i+1) - hA x i = 1 ∨ hA x (i+1) - hA x i = -1 := by
  rcases le_or_gt 0 i with hi | hi
  · rw [hA_step_nonneg x hi]
    exact sigma_cases _ _
  · rw [hA_step_neg x hi]
    have := sigma_cases (block edgeA_strict (i+1).natAbs) x
    omega

theorem hA_event (i a : ℤ) (ha : a = 1 ∨ a = -1) :
    IsOpen {x : X | hA x (i+1) - hA x i = a} ∧
      {x : X | hA x (i+1) - hA x i = a}.Nonempty := by
  constructor
  · exact (isOpen_discrete ({a} : Set ℤ)).preimage
      ((continuous_hA (i+1)).sub (continuous_hA i))
  · rcases le_or_gt 0 i with hi | hi
    · obtain ⟨h₁,h₂⟩ := sigma_nontrivial (block edgeA_strict i.natAbs)
      rcases ha with rfl | rfl
      · obtain ⟨x,hx⟩ := h₁
        exact ⟨x, (hA_step_nonneg x hi).trans hx⟩
      · obtain ⟨x,hx⟩ := h₂
        exact ⟨x, (hA_step_nonneg x hi).trans hx⟩
    · obtain ⟨h₁,h₂⟩ := sigma_nontrivial (block edgeA_strict (i+1).natAbs)
      rcases ha with rfl | rfl
      · obtain ⟨x,hx⟩ := h₂
        exact ⟨x, (hA_step_neg x hi).trans (by rw [hx, neg_neg])⟩
      · obtain ⟨x,hx⟩ := h₁
        exact ⟨x, (hA_step_neg x hi).trans (by rw [hx])⟩

theorem radialA_lip (x : X) {a b : ℕ} (hab : a ≤ b) :
    |radialA x b - radialA x a| ≤ (b : ℤ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [abs_le] at ih ⊢
    rw [radialA_succ]
    have := sigma_cases (block edgeA_strict b) x
    omega

theorem hA_lip (x : X) (a b : ℤ) : hA x a - hA x b ≤ |a-b| := by
  unfold hA
  rw [Int.abs_eq_natAbs]
  rcases le_total a.natAbs b.natAbs with h | h
  · have := abs_le.mp (radialA_lip x h)
    omega
  · have := abs_le.mp (radialA_lip x h)
    omega

theorem radialA_bound (x : X) (n : ℕ) : -(n : ℤ) ≤ radialA x n ∧ radialA x n ≤ (n : ℤ) := by
  simpa using abs_le.mp (radialA_lip x (Nat.zero_le n))

/-- Once all signs are ordered, the height gap is nondecreasing in the radius. -/
theorem radialA_gap {x y : X} {J a b : ℕ}
    (ht : ∀ j ≥ J, sigma j y ≤ sigma j x)
    (ha : edgeA J ≤ a) (hab : a ≤ b) :
    radialA x a - radialA y a ≤ radialA x b - radialA y b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    rw [radialA_succ x b, radialA_succ y b]
    have := ht _ (le_block edgeA_strict (ha.trans hb))
    omega

/-- The same finite prefix cost works for every pair with the given onset. -/
theorem hA_prefix (m : ℕ) :
    ∃ D : ℕ, ∀ x y : X, Late x y m → ∀ i : ℤ, hA y i - hA x i ≤ (D : ℤ) := by
  obtain ⟨J,hJ⟩ := sigma_tail m
  refine ⟨2 * edgeA J, ?_⟩
  intro x y h i
  unfold hA
  rcases le_total i.natAbs (edgeA J) with hi | hi
  · have := radialA_bound x i.natAbs
    have := radialA_bound y i.natAbs
    omega
  · have := radialA_bound x (edgeA J)
    have := radialA_bound y (edgeA J)
    have := radialA_gap (hJ x y h) le_rfl hi
    omega

theorem radialA_in_block (x : X) {j n : ℕ} (hl : edgeA j ≤ n) (hr : n ≤ edgeA (j+1)) :
    radialA x n = radialA x (edgeA j) + ((n : ℤ) - edgeA j) * sigma j x := by
  simpa only [radialA, nsmul_eq_mul, Nat.cast_sub hl] using
    sum_block edgeA_strict (fun k => sigma k x) hl hr

theorem hA_lower {j : ℕ} {x : X} (hx : sigma j x = 1) (i : ℤ)
    (hi : |i| ≤ (edgeA (j+1) : ℤ)) : |i| - 2 * (edgeA j : ℤ) ≤ hA x i := by
  unfold hA
  rw [Int.abs_eq_natAbs] at hi ⊢
  rcases le_total i.natAbs (edgeA j) with h | h
  · have := radialA_bound x i.natAbs
    omega
  · rw [radialA_in_block x h (by omega), hx, mul_one]
    have := radialA_bound x (edgeA j)
    omega

theorem hA_upper {j : ℕ} {y : X} (hy : sigma j y = -1) (i : ℤ)
    (hi : |i| ≤ (edgeA (j+1) : ℤ)) : hA y i ≤ 2 * (edgeA j : ℤ) - |i| := by
  unfold hA
  rw [Int.abs_eq_natAbs] at hi ⊢
  rcases le_total i.natAbs (edgeA j) with h | h
  · have := radialA_bound y i.natAbs
    omega
  · rw [radialA_in_block y h (by omega), hy, mul_neg_one]
    have := radialA_bound y (edgeA j)
    omega

theorem hA_cross {x y : X} {m : ℕ} (h : Late x y m) : CrossingA (hA x) (hA y) := by
  intro N
  obtain ⟨J,hJ⟩ := sigma_tail m
  obtain ⟨j,hj,hx,hy⟩ := sigma_cross h (max J N)
  have hM : N ≤ edgeA (j+1) :=
    (le_max_right J N).trans (hj.trans ((Nat.le_succ j).trans (edgeA_strict.id_le _)))
  refine ⟨edgeA j, edgeA (j+1), hM, edgeA_growth j, hA_lower hx, hA_upper hy, ?_⟩
  intro i hi
  have hL := hA_lower hx (edgeA (j+1)) (by simp)
  have hU := hA_upper hy (edgeA (j+1)) (by simp)
  rw [abs_of_nonneg (by positivity), hA_natCast] at hL hU
  rw [Int.abs_eq_natAbs] at hi
  have hgap := radialA_gap (a := edgeA (j+1)) (hJ x y h)
    (edgeA_strict.monotone ((le_max_left J N).trans (hj.trans (Nat.le_succ j))))
    (show edgeA (j+1) ≤ i.natAbs by omega)
  unfold hA
  omega

end IBWS
