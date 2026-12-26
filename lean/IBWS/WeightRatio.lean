module

public import IBWS.Curve
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Uniform one-step bounds and subadditive transport on the two tails -/

open Filter Real
open scoped Topology
namespace IBWS.Interp

variable {a b : ℕ → ℝ}

theorem rho_anti (ha : Profile a) (hb : Profile b) : Antitone (rho a b) := by
  intro i j hij
  exact exp_le_exp.mpr (sub_le_sub (ha.mono (by omega)) (hb.mono (by omega)))

theorem rho_ratio (ha : Profile a) (hb : Profile b) (n : ℕ) (i : ℤ) :
    rho a b i / rho a b (i+n) ≤ exp (a n + b n) := by
  have hl : a (-i).toNat ≤ a (-(i+n)).toNat + a n :=
    (ha.mono (by omega)).trans (ha.add _ _)
  have hr : b (i+n).toNat ≤ b i.toNat + b n :=
    (hb.mono (by omega)).trans (hb.add _ _)
  rw [rho, rho, ← exp_sub, exp_le_exp]
  linarith only [hl, hr]

/-- In one step at most one half of the logarithmic profile changes. -/
theorem rho_edge (ha : Profile a) (hb : Profile b) (i : ℤ) :
    exp (-2) ≤ rho a b (i+1) / rho a b i ∧ rho a b (i+1) / rho a b i ≤ 1 := by
  refine ⟨?_, (div_le_one (exp_pos _)).mpr (rho_anti ha hb (by omega))⟩
  rw [rho, rho, ← exp_sub, exp_le_exp]
  by_cases hi : i < 0
  · have hl : a (-i).toNat ≤ a (-(i+1)).toNat + a 1 :=
      (ha.mono (by omega)).trans (ha.add _ _)
    rw [show (i+1).toNat = i.toNat by omega]
    linarith only [hl, ha.first]
  · have hr : b (i+1).toNat ≤ b i.toNat + b 1 :=
      (hb.mono (by omega)).trans (hb.add _ _)
    rw [show (-(i+1)).toNat = (-i).toNat by omega]
    linarith only [hr, hb.first]

theorem rho_limits (ha : Profile a) (hb : Profile b) :
    Tendsto (rho a b) atTop (𝓝 0) ∧ Tendsto (rho a b) atBot atTop := by
  have ht : Tendsto Int.toNat atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n : ℤ)] with i hi
    omega
  constructor
  · apply (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hb.grows.comp ht))).congr'
    filter_upwards [eventually_ge_atTop (0:ℤ)] with i hi
    simp only [Function.comp_apply, rho, show (-i).toNat = 0 by omega, ha.zero, zero_sub]
  · apply (tendsto_exp_atTop.comp (ha.grows.comp (ht.comp tendsto_neg_atBot_atTop))).congr'
    filter_upwards [eventually_le_atBot (0:ℤ)] with i hi
    simp only [Function.comp_apply, rho, show i.toNat = 0 by omega, hb.zero, sub_zero]

end IBWS.Interp
