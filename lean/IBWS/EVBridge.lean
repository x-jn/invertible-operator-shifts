module

public import IBWS.Annihilator
public import IBWS.AnalyticVector
public import IBWS.DualModel
public import IBWS.Diverges
public import IBWS.Concavity
public import IBWS.PostEV

@[expose] public section

/-! # Where the specialized consequence of Esterle–Volberg is used

The reduction to a nonzero proper closed subspace and all spectral and
numerical hypotheses are proved here. The result on translation-invariant
subspaces is the sole additional input to this supplementary construction.
-/

namespace IBWS.Interp

theorem ev_contradiction (ev : EV58) {a : ℕ → ℝ} {F : ℤ → ℂ}
    (ha : Regular a) (hap : Profile a) (hf : ∃ i, F i ≠ 0)
    (hfront : Front F) (hrapid : Rapid a F) (ht : Testable (v a) F)
    (hb : ∃ b : Scalars, b ≠ 0 ∧ Kills (v a) F b) : False := by
  obtain ⟨T,R,ho,hσ⟩ := dual_model ha hap
  have hv : ∀ i, 0 < v a i := fun _ => Real.exp_pos _
  obtain ⟨M,hm,h0,h1,hT,hR,hkill⟩ := kills_space hv ho ht hf hb
  obtain ⟨b,hb',hne,hpos⟩ := ev (v a) T R hv ho hσ (v_diverges ha.zero)
    (v_monotone ha.zero) (v_concave ha.zero) (v_ratio ha) M hm h0 h1 hT hR
  obtain ⟨h,hn,hmaj,hann⟩ := kills_analytic ha.zero hne ((hkill b).mp hb') hpos
  obtain ⟨k,hk⟩ := hf
  exact hk (postEV a F h ha hfront hrapid hn hmaj hann k)

end IBWS.Interp
