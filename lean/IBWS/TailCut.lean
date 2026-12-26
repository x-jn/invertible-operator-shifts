module

public import IBWS.Regular
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Uniform coefficients of the analytic truncations

At index j − N the convolution splits into a finite Cauchy coefficient and
an absolutely summable remainder. Taking two extra units of decay leaves
the same summable majorant for every pair of indices.
-/

noncomputable section
open Real
namespace IBWS.Interp

variable {a : ℕ → ℝ} {F : ℤ → ℂ} {h : ℕ → ℂ} {p C : ℝ}

/-- The discarded tail sums to the negative of the coefficient of degree j. -/
theorem Annihilates.tail (hz : Annihilates h F) (N j : ℕ) :
    HasSum (fun n : ℕ => h (j + (n+1)) * F (-((N + (n+1) : ℕ) : ℤ)))
      (-cauchy h (cut F N) j) := by
  have hs := (hasSum_nat_add_iff' (j+1)).mpr (hz ((j:ℤ) - N))
  have he : ∑ i ∈ Finset.range (j+1), h i * F ((j:ℤ) - N - i) =
      cauchy h (cut F N) j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [cut, Nat.cast_sub hle, sub_right_comm]
  rw [he, zero_sub] at hs
  refine hs.congr_fun fun n => ?_
  rw [show n + (j+1) = j + (n+1) by omega,
    show (j : ℤ) - N - ↑(j + (n+1)) = -((N + (n+1) : ℕ) : ℤ) by omega]

/-- The same D works for every translate N and every coefficient j. -/
theorem tail_cut (ha : Regular a) (hm : Major a h C) (hr : Rapid a F)
    (hz : Annihilates h F) (hp : 0 < p) :
    ∃ D : ℝ, ∀ N : ℕ, Major a (cauchy h (cut F N)) (D - p * a N) := by
  obtain ⟨E, hE⟩ := hr (p+2) (by linarith)
  let S := ∑' n : ℕ, exp (-a n)
  refine ⟨C + E + S, ?_⟩
  intro N j
  let L := C + E - p * a N + a j
  have hb (n : ℕ) :
      ‖h (j + (n+1)) * F (-((N + (n+1) : ℕ) : ℤ))‖ ≤ exp L * exp (-a n) := by
    rw [norm_mul]
    refine (mul_le_mul (hm _) (hE _) (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    unfold L
    linarith only [ha.add j (n+1), ha.mono (Nat.le_succ n),
      ha.mono (Nat.le_add_left (n+1) N),
      mul_le_mul_of_nonneg_left (ha.mono (Nat.le_add_right N (n+1))) hp.le]
  have hS : S ≤ exp S := by linarith only [add_one_le_exp S]
  calc
    ‖cauchy h (cut F N) j‖ = ‖-cauchy h (cut F N) j‖ := (norm_neg _).symm
    _ ≤ exp L * S :=
      (hz.tail N j).norm_le_of_bounded (ha.summable.hasSum.mul_left (exp L)) hb
    _ ≤ exp L * exp S := mul_le_mul_of_nonneg_left hS (exp_pos _).le
    _ = exp (C + E + S - p * a N + a j) := by rw [← exp_add]; unfold L; congr 1; ring

end IBWS.Interp
