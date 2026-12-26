module

public import IBWS.Dimension
public import IBWS.Positive
public import IBWS.Shift
public import IBWS.Stability
public import IBWS.WeightsB

@[expose] public section

/-! # Construction of the second operator model -/
open MeasureTheory Filter Real
open scoped Topology
namespace IBWS

theorem fibre_nontrivial : Nontrivial Fibre := by
  obtain ⟨v,hv,_⟩ := mult_eigen (IsMult.one (μ := μX)) measurable_const
    (c := 1) (by simp)
  exact ⟨v,0,hv⟩

variable {ε : ℝ}

private theorem unweighted_close {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (A : ℤ → H →L[ℂ] H) (T : Seq H →L[ℂ] Seq H)
    (hT : ∀ (x : Seq H) (i : ℤ), T x (i+1) = A i (x i))
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ i, ‖A i - 1‖ ≤ δ) :
    ∃ U : Seq H →L[ℂ] Seq H,
      (∀ (x : Seq H) (i : ℤ), U x (i+1) = x i) ∧ ‖T - U‖ ≤ δ := by
  obtain ⟨U,_,hu⟩ := exists_reindex (fun _ => (1 : H →L[ℂ] H)) (-1) 1
    zero_le_one (fun _ => by simp)
  have hU (x : Seq H) (i : ℤ) : U x (i+1) = x i := by
    rw [hu, add_assoc, add_neg_cancel, add_zero]
    rfl
  refine ⟨U,hU,norm_shift_le (T-U) (fun i => A i - 1) δ hδ hd ?_⟩
  intro x i
  change T x (i+1) - U x (i+1) = A i (x i) - x i
  rw [hT,hU]

/-- This record includes the precise inverse coordinate action. -/
structure SystemB (ε : ℝ) (A B : ℤ → Fibre →L[ℂ] Fibre) (T R U : Space →L[ℂ] Space) : Prop
    extends PositiveData (aB ε) (exp (-2*ε)) A B where
  limit : Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0)
  right : ∀ (f : Space) (i : ℤ), T f (i+1) = A i (f i)
  left : ∀ (f : Space) (i : ℤ), R f i = B i (f (i+1))
  rt : R ∘L T = 1
  tr : T ∘L R = 1
  contractive : ‖T‖ ≤ 1
  unit : ∀ (f : Space) (i : ℤ), U f (i+1) = f i
  close : ‖T - U‖ ≤ 1 - exp (-2*ε)
  sep : Separates T
  stable : StronglyStable T
  costable : StronglyStable (ContinuousLinearMap.adjoint T)

theorem modelB (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (A B : ℤ → Fibre →L[ℂ] Fibre) (T R U : Space →L[ℂ] Space), SystemB ε A B T R U := by
  have : Nontrivial Fibre := fibre_nontrivial
  obtain ⟨A,B,h⟩ := positiveData (μ := μX) (aB ε) (exp (-2 * ε)) (exp_pos _)
    (aB_measurable ε) (aB_bounds hε)
  obtain ⟨T,R,hT,hR,rt,tr,tn,_,_,_⟩ :=
    exists_shift A B 1 (exp (-2 * ε))⁻¹ zero_le_one (by positivity)
      h.normA h.normB h.ba h.ab
  have lim : Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (aB_tail hε)
    intro i
    apply h.dist
    · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (cB_pos hε _).le)
    · exact fun x => (aB_radius_bound hε i x).1
  have hl : exp (-2 * ε) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨U,hU,hu⟩ := unweighted_close A T hT (sub_nonneg.mpr hl)
    (fun i => h.dist i _ hl (fun x => (aB_bounds hε i x).1))
  have hs : Realizes T (wB ε) 1 := by
    intro f i
    rw [hT]
    simpa only [one_mul, aB] using h.mult i (f i)
  obtain ⟨st,cost⟩ := stable_pair (wB_uniform hε) (wB_anti hε) hs (wB_limits hε)
  exact ⟨A,B,T,R,U,h,lim,hT,hR,rt,tr,tn,hU,hu,separatesB hε hε1 hs,st,cost⟩

end IBWS
