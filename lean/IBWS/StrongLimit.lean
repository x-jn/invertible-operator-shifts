module

public import IBWS.Obstruction
public import IBWS.Hyper
public import IBWS.RootPower

@[expose] public section

/-! # A nonscalar subsequential strong limit of roots gives a hyperinvariant subspace -/

namespace IBWS

theorem strongCriterion : StrongCriterion := by
  intro E _ _ _ V n X hn hlim hns
  obtain ⟨f,u,hf,hu,ha⟩ :=
    power_obstruction (fun j => rootPower_nonneg V (n j)) hn hlim hns
  apply hasHyper_iff_not_separates.mpr
  intro h
  obtain ⟨D,hd,hne⟩ := h f u hf hu
  exact hne (ha D (rootPower_bound V D n hd))

end IBWS
