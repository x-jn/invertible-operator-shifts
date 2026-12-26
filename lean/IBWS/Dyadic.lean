module

public import IBWS.AnalyticSpec
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Iteration of the four-step analytic estimate

We keep the coefficient in front of the boundary scale independent of the
later truncation length and of the arbitrarily large decay exponent.
-/

noncomputable section
open Real
namespace IBWS.Interp
variable {f : ℂ → ℂ} {a : ℕ → ℝ} {t B C : ℝ}

theorem Good.mono (h : Good f t B) (hle : B ≤ C) : Good f t C := by
  intro ζ hζ
  obtain ⟨q,hq,hb⟩ := h ζ hζ
  exact ⟨q,hq,(exp_le_exp.mpr (neg_le_neg hle)).trans hb⟩

theorem scale_quarter (h : 1/t ≤ 4 * scale a t) (ht : 0 < t) (ht' : t ≤ 1) :
    1/4 ≤ scale a t := by
  have h1 : 1 ≤ 1/t := (le_div_iff₀ ht).mpr (by linarith)
  linarith

theorem dyadic_good
    (lower : ∀ {t : ℝ}, 0 < t → t ≤ 1 → 1/t ≤ 4 * scale a t)
    (double : ∀ {t : ℝ}, 0 < t → 131072 * scale a (2*t) ≤ scale a t)
    (base : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1/4 ≤ t → t ≤ 1/2 → Good f t B)
    (step : ∀ t B : ℝ, 0 < t → t ≤ 1/4 → 0 ≤ B →
      Good f (2*t) B → Good f t (2401 * (C + 200*scale a t + B))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → Good f t (K * scale a t) := by
  obtain ⟨B,hB,hbase⟩ := base
  let K := 4*B + 20000*|C| + 1000000
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro t ht ht'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/4 : ℝ) / t) (show (1 : ℝ) < 2 by norm_num)
  have hint := (div_lt_iff₀ ht).mp hn
  clear hn
  induction n generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hint
    refine (hbase t hint.le ht').mono ?_
    have hl := scale_quarter (lower ht (by linarith)) ht (by linarith)
    have hs := mul_le_mul_of_nonneg_left hl hK
    unfold K at *
    linarith [abs_nonneg C]
  | succ n ih =>
    have hl := scale_quarter (lower ht (by linarith)) ht (by linarith)
    have hs := mul_le_mul_of_nonneg_left hl hK
    by_cases h : 1/4 ≤ t
    · apply (hbase t h ht').mono
      unfold K at *
      linarith [abs_nonneg C]
    have h2t : 0 < 2*t := by positivity
    have h2 : 2*t ≤ 1/2 := by linarith
    have h2s := scale_quarter (lower h2t (by linarith)) h2t (by linarith)
    rw [pow_succ,mul_assoc] at hint
    refine (step t _ ht (le_of_not_ge h) (mul_nonneg hK (by linarith))
      (ih (2*t) h2t h2 hint)).mono ?_
    have hd := mul_le_mul_of_nonneg_left (double ht) hK
    have hm := mul_le_mul_of_nonneg_left hl (abs_nonneg C)
    have hb' := mul_nonneg hB (show 0 ≤ scale a t by linarith)
    unfold K at *
    linarith only [hd,hm,hb',hl,le_abs_self C,abs_nonneg C]

end IBWS.Interp
