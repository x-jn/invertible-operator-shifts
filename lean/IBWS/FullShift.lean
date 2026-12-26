module

public import IBWS.FullSOT
public import IBWS.LogLimit
public import IBWS.OrientedGram
public import IBWS.RootIntertwine

@[expose] public section

/-! # Strong convergence of the actual roots on the entire shift space -/

noncomputable section
open Filter
open scoped Topology
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : ℝ} {d : ℤ} {W : ℤ → Op H} {T : Op (Seq H)} {X : Op H}

theorem rootPower_le (V : Op H) (m : ℕ) (hm : 0 < m) : ‖rootPower V m‖ ≤ ‖V‖ := by
  apply le_of_pow_le_pow_left₀ hm.ne' (norm_nonneg _)
  rw [← CFC.norm_pow ℝ _ m hm.ne' (IsSelfAdjoint.of_nonneg (rootPower_nonneg V m)),
      rootPower_pow V m hm, CFC.norm_abs]
  exact norm_pow_le' V hm

theorem root_on_single (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented d W T)
    (i : ℤ) (m : ℕ) (hm : 0 < m) (v : H) :
    rootPower T m (lp.single 2 i v) =
      lp.single 2 i (geometric (fun k : ℕ => W (i+k*d)) m v) :=
  root_intertwine (V := T) hm (geometric_nonneg (fun k : ℕ => W (i+k*d)) m)
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 i)
    (oriented_gram ha hw hc ht i m hm) v

theorem full_root_limit (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented d W T)
    (hl : ∀ i : ℤ, SOT (fun k : ℕ => W (i+k*d)) X) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) (i : ℤ), Y f i = X (f i)) ∧ SOT (rootPower T) Y := by
  apply full_sot (rootPower_le T)
  intro i v
  have h := geometric_limit ha (fun _ => hw _) (hl i) v
  apply ((lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 i).continuous.tendsto _ |>.comp h).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (root_on_single ha hw hc ht i m hm v).symm

theorem right_root_limit (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented 1 W T)
    (hl : ∀ v, Tendsto (fun i : ℤ => W i v) atTop (𝓝 (X v))) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) (i : ℤ), Y f i = X (f i)) ∧ SOT (rootPower T) Y := by
  apply full_root_limit ha hw hc ht
  intro i v
  have h : Tendsto (fun k : ℕ => i+(k:ℤ)*1) atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop (j-i).natAbs] with n hn
    omega
  exact (hl v).comp h

end IBWS
