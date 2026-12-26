module

public import IBWS.LogLimit
public import IBWS.Oriented
public import IBWS.DualShift
public import IBWS.Obstruction

@[expose] public section

/-! # One nonscalar limit along an oriented half of the shift

Compression at a single coordinate suffices. The proof for the opposite end
uses the adjoint so that no additional inverse-shift assumption is needed.
-/

noncomputable section
open Filter
open scoped Topology
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : ℝ} {d : ℤ} {W : ℤ → Op H} {T : Op (Seq H)} {X : Op H}

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
private theorem signal_nonzero {v : H} (hv : v ≠ 0) :
    (lp.single 2 0 v : Seq H) ≠ 0 := by
  intro hz
  exact hv (by simpa using congrArg (fun x : Seq H => x 0) hz)

theorem oriented_hyper (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented d W T)
    (hl : SOT (centralPath d W) X) (hn : Nonscalar X) : HasHyper T := by
  have hw' : ∀ i, InBand a b (centralPath d W i) := fun _ => hw _
  have hc' : ∀ i j, Commute (centralPath d W i) (centralPath d W j) := fun _ _ => hc _ _
  obtain ⟨f,u,hf,hu,h⟩ := power_obstruction (geometric_nonneg (centralPath d W))
    (tendsto_id : Tendsto (fun j : ℕ => j) atTop atTop) (geometric_limit ha hw' hl) hn
  apply hasHyper_iff_not_separates.mpr
  intro hs
  obtain ⟨D,hd,hne⟩ := hs _ _ (signal_nonzero hf) (signal_nonzero hu)
  apply hne
  rw [lp.inner_single_left]
  apply h (centralBlock D)
  refine ⟨‖D‖, norm_nonneg _, ?_⟩
  intro j hj v
  simp only [id_eq] at hj ⊢
  rw [geometric_pow ha hw' hc' j hj]
  exact central_power ht D hd j v

theorem shift_pos_hyper (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented 1 W T)
    (hl : ∀ v, Tendsto (fun i : ℤ => W i v) atTop (𝓝 (X v))) (hn : Nonscalar X) :
    HasHyper T := by
  apply oriented_hyper ha hw hc ht _ hn
  intro v
  simpa [centralPath, Function.comp_def] using (hl v).comp tendsto_natCast_atTop_atTop

theorem shift_neg_hyper (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented 1 W T)
    (hl : ∀ v, Tendsto (fun i : ℤ => W i v) atBot (𝓝 (X v))) (hn : Nonscalar X) :
    HasHyper T := by
  apply hasHyper_of_adjoint
  apply oriented_hyper ha (fun i => hw (i-1)) (fun _ _ => hc _ _)
    (oriented_adjoint ht (fun i => (hw i).1)) _ hn
  intro v
  have h : Tendsto (fun n : ℕ => -(n:ℤ) - 1) atTop atBot :=
    by
      apply tendsto_atBot.2
      intro i
      filter_upwards [eventually_ge_atTop i.natAbs] with n hn
      omega
  simpa [centralPath, Function.comp_def] using (hl v).comp h

end IBWS
