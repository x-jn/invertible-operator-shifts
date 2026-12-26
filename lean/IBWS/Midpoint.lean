module

public import IBWS.FibreSpec
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Midpoint projections

Translation by half of the `k`-th alphabet exchanges the two half-cylinders.
These translations tend to the identity in the product topology, so their
actions on L² converge strongly to the identity. This proves weak convergence
of the projections without approximating by cylinder functions.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace IBWS

variable {E : ℕ → FibreOp}

private lemma abs_mid_le (k : ℕ) (x : X) : |mid k x| ≤ 1 := by
  unfold mid
  split <;> simp

theorem mid_exists : ∃ E, MidFamily E := by
  have hm (k : ℕ) : Measurable (mid k) := by
    let f : ZMod (q k) → ℝ := fun z => if 2^k ≤ z.val then 1 else 0
    exact (measurable_of_countable f).comp (measurable_pi_apply k)
  choose E _ hE using fun k => exists_mult (μ := μX) (mid k) 1 (hm k)
    zero_le_one (abs_mid_le k)
  exact ⟨E, hE⟩

theorem MidFamily.norm_le (hE : MidFamily E) (k : ℕ) : ‖E k‖ ≤ 1 :=
  mult_norm_le (hE k) zero_le_one (abs_mid_le k)

theorem MidFamily.symm (hE : MidFamily E) (k : ℕ) (u v : Fibre) :
    inner ℂ (E k u) v = inner ℂ u (E k v) :=
  mult_symm (hE k) u v

theorem MidFamily.idem (hE : MidFamily E) (k : ℕ) : E k ∘L E k = E k := by
  apply mult_ext (mult_comp (hE k) (hE k))
  have h : (fun x => mid k x * mid k x) = mid k := by
    funext x
    unfold mid
    split <;> simp
  rw [h]
  exact hE k

private def flipDigit (k : ℕ) : X := Pi.single k ((2^k : ℕ) : ZMod (q k))

private lemma flipDigit_tendsto : Tendsto flipDigit atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [flipDigit, ne_of_lt hk]

private lemma mid_flip (k : ℕ) (x : X) : mid k (flipDigit k + x) = 1 - mid k x := by
  have hq : q k = 2^k * 2 := pow_succ _ _
  have hk : 0 < (2:ℕ)^k := by positivity
  have ht : (flipDigit k k).val = 2^k := by
    rw [flipDigit, Pi.single_eq_same, ZMod.val_natCast_of_lt (by omega)]
  have hx := (x k).val_lt
  unfold mid
  rw [Pi.add_apply]
  by_cases h : 2^k ≤ (x k).val
  · rw [ZMod.val_add_of_le (by omega), ite_eq_right (by omega), ite_eq_left h, sub_self]
  · rw [ZMod.val_add_of_lt (by omega), ite_eq_left (by omega), ite_eq_right h, sub_zero]

private def translate (k : ℕ) : Fibre →ₗᵢ[ℂ] Fibre :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left μX (flipDigit k))

private lemma translate_strong (v : Fibre) :
    Tendsto (fun k => translate k v) atTop (𝓝 v) := by
  let G : C(X, C(X, X)) := (ContinuousMap.mk (fun p : X × X => p.1 + p.2) continuous_add).curry
  have hg : Tendsto (fun k => G (flipDigit k)) atTop (𝓝 (G 0)) :=
    (G.continuous.tendsto 0).comp flipDigit_tendsto
  have hp (a : X) : MeasurePreserving (G a) μX μX := measurePreserving_add_left μX a
  have h := (tendsto_const_nhds (x := v)).compMeasurePreservingLp hg
    (fun k => hp (flipDigit k)) (hp 0) (by simp)
  have hid : Lp.compMeasurePreserving (G 0) (hp 0) v = v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving v (hp 0)] with x hx
    exact hx.trans (congrArg (fun y => v y) (zero_add x))
  rw [hid] at h
  exact h

private lemma translate_mid (hE : MidFamily E) (k : ℕ) (v : Fibre) :
    translate k (E k v) = translate k v - E k (translate k v) := by
  let s := (flipDigit k + ·)
  have hs : MeasurePreserving s μX μX := measurePreserving_add_left μX _
  have ht (w : Fibre) : translate k w =ᵐ[μX] w ∘ s := Lp.coeFn_compMeasurePreserving w hs
  apply Lp.ext
  filter_upwards [ht (E k v), ht v, hs.quasiMeasurePreserving.ae (hE k v),
    hE k (translate k v), Lp.coeFn_sub (translate k v) (E k (translate k v))]
    with x he hv hm hw hd
  rw [he, hd, Pi.sub_apply, hw, hv, Function.comp_apply, Function.comp_apply, hm]
  dsimp [s]
  rw [mid_flip, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]

private lemma norm_mid_inner (hE : MidFamily E) (k : ℕ) (u v : Fibre) :
    ‖inner ℂ u (E k v)‖ ≤ ‖u‖ * ‖v‖ := by
  apply (norm_inner_le_norm u (E k v)).trans
  exact mul_le_mul_of_nonneg_left (((E k).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hE.norm_le k))) (norm_nonneg _)

/-- The midpoint projections converge weakly to half the identity. -/
theorem MidFamily.weak (hE : MidFamily E) (u v : Fibre) :
    Tendsto (fun k => inner ℂ u (E k v)) atTop (𝓝 (inner ℂ u ((2:ℂ)⁻¹ • v))) := by
  have lim (w : Fibre) : Tendsto (fun k => ‖w - translate k w‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := w)).sub (translate_strong w)).norm
  have hu : Tendsto (fun k => inner ℂ (u - translate k u) (E k v)) atTop (𝓝 0) := by
    exact squeeze_zero_norm (fun k => norm_mid_inner hE k _ _) (by
      simpa only [zero_mul] using (lim u).mul_const ‖v‖)
  have hv : Tendsto (fun k => inner ℂ (translate k u) (E k (v - translate k v)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => norm_mid_inner hE k _ _) ?_
    simp only [LinearIsometry.norm_map]
    simpa only [mul_zero] using (lim v).const_mul ‖u‖
  have h := ((hu.add hv).add_const (inner ℂ u v)).const_mul (2:ℂ)⁻¹
  rw [zero_add, zero_add, ← inner_smul_right] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have hpair := (translate k).inner_map_map u (E k v)
  rw [translate_mid hE, inner_sub_right, LinearIsometry.inner_map_map] at hpair
  rw [inner_sub_left, map_sub, inner_sub_right,
    show inner ℂ (translate k u) (E k (translate k v)) = inner ℂ u v - inner ℂ u (E k v) by
      rw [← hpair, sub_sub_cancel]]
  ring

end IBWS
