module

public import IBWS.Rates

@[expose] public section

/-! # Two-sided bounds for the accumulated inverse cost

Write S(n) for the sum of the first n slopes. We bound the increments
of S(n) log(n+2) from above and below. The contribution of the old terms
is between zero and one because S(n) ≤ n. The last term is controlled by
the squaring rule for the block endpoints. -/

open Filter Finset Real
namespace IBWS

variable {ε : ℝ}

private theorem cost_last (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ε / 2 ≤ costB ε n * log ((n:ℝ)+3) ∧ costB ε n * log ((n:ℝ)+3) ≤ 20000 := by
  let j := block edgeB_strict n
  let e := (edgeB (j+1) : ℝ)
  have he : 2 ≤ e := by unfold e; exact_mod_cast edgeB_ge_two (j := j+1) (by omega)
  have he' : 0 < e := by linarith
  have hel : 0 < log e := edgeB_log_pos j
  have hn : (n:ℝ) + 1 ≤ e := by
    unfold e
    exact_mod_cast (show n + 1 ≤ edgeB (j+1) from block_right edgeB_strict n)
  have hn' : 0 < (n:ℝ) + 3 := by positivity
  have helo : log ((n:ℝ)+3) ≤ 2 * log e := by
    have h := log_le_log hn' (show (n:ℝ) + 3 ≤ e^2 by nlinarith)
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hehi : log e ≤ 2 * log ((n:ℝ)+3) := by
    have hh : e ≤ ((n:ℝ)+3)^2 := by
      by_cases h : 1 ≤ j
      · have hl : (edgeB j : ℝ) ≤ n := by
          exact_mod_cast block_left edgeB_strict edgeB_zero n
        unfold e
        rw [edgeB_square h, Nat.cast_pow]
        gcongr
        linarith
      · have he4 : e = 4 := by unfold e; rw [show j = 0 by omega]; norm_num [edgeB]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log he' hh
  have hl : 1/2 ≤ log ((n:ℝ)+3) := by
    refine le_trans ?_ (log_le_log (show (0:ℝ) < 2 by norm_num)
      (show (2:ℝ) ≤ n+3 by linarith [Nat.cast_nonneg (α := ℝ) n]))
    convert one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num) using 1
    norm_num
  have hpos : 0 < log ((n:ℝ)+3) := by linarith
  change ε / 2 ≤ min ε (10000 / log e) * _ ∧ min ε (10000 / log e) * _ ≤ _
  constructor
  · rw [← div_le_iff₀ hpos, le_min_iff, div_le_iff₀ hpos, div_le_div_iff₀ hpos hel]
    exact ⟨by nlinarith, by nlinarith⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hel]
    linarith

private theorem cost_prefix (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    0 ≤ (∑ s ∈ range n, costB ε s) * (log ((n:ℝ)+3) - log ((n:ℝ)+2)) ∧
    (∑ s ∈ range n, costB ε s) * (log ((n:ℝ)+3) - log ((n:ℝ)+2)) ≤ 1 := by
  have hs : 0 ≤ ∑ s ∈ range n, costB ε s :=
    sum_nonneg fun _ _ => (cB_pos hε _).le
  have hb : (∑ s ∈ range n, costB ε s) ≤ (n:ℝ) + 2 := by
    calc
      _ ≤ ∑ _s ∈ range n, (1:ℝ) := sum_le_sum fun _ _ => (cB_le ε _).trans hε1
      _ ≤ _ := by simp
  have h2 : 0 < (n:ℝ)+2 := by positivity
  have h3 : 0 < (n:ℝ)+3 := by positivity
  have hd := sub_nonneg.mpr (log_le_log h2 (show (n:ℝ)+2 ≤ n+3 by linarith))
  refine ⟨mul_nonneg hs hd, (mul_le_mul_of_nonneg_right hb hd).trans ?_⟩
  rw [← log_div h3.ne' h2.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h3 h2)) h2.le).trans ?_
  rw [mul_sub, mul_div_cancel₀ _ h2.ne']
  linarith

/-- This comparison already holds at every length, including length zero. -/
theorem cost_bounds_all (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ε / 2 * n / log (n+2) ≤ (∑ s ∈ range n, costB ε s) ∧
    (∑ s ∈ range n, costB ε s) ≤ 20001 * n / log (n+2) := by
  have hp (m : ℕ) : 0 < log ((m:ℝ)+2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [div_le_iff₀ (hp n), le_div_iff₀ (hp n)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, show (n:ℝ) + 1 + 2 = n + 3 by ring]
    obtain ⟨h₁,h₂⟩ := cost_last hε hε1 n
    obtain ⟨h₃,h₄⟩ := cost_prefix hε hε1 n
    constructor <;> linarith [ih.1, ih.2]

theorem cost_bounds (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ n : ℕ in atTop,
      l * n / Real.log (n+2) ≤ (∑ s ∈ Finset.range n, costB ε s) ∧
      (∑ s ∈ Finset.range n, costB ε s) ≤ u * n / Real.log (n+2) :=
  ⟨ε / 2, 20001, by positivity, by norm_num, Eventually.of_forall (cost_bounds_all hε hε1)⟩

end IBWS
