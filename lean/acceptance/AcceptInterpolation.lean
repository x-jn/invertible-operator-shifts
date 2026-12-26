module

import Solution

open IBWS IBWS.Interp
#print IBWS.Interp.Interpolated
#print IBWS.Interp.EV58
#print IBWS.Interp.Ordinary
#print IBWS.Interp.Diverges
#print IBWS.Interp.LogMonotone
#print IBWS.Interp.LogConcave
#print IBWS.Interp.RatioZero
#print IBWS.Interp.quotient
#print IBWS.Interp.moment
#print IBWS.Interp.digit
#print IBWS.Interp.node
#print IBWS.Interp.level
#print IBWS.Interp.line
#print IBWS.Interp.curve
#print IBWS.Interp.amp
#print IBWS.Interp.rho
#print IBWS.Interp.weights
#print IBWS.Interp.edge
example : Interpolated := theoremInterpolation
example {T : V₂ ν →L[ℂ] V₂ ν} (ht : Realizes T weights 1) :
    TrivialHyperlat T := (curve_separates_direct ht).trivial
example (ev : EV58) {T : V₂ ν →L[ℂ] V₂ ν} (ht : Realizes T weights 1) :
    TrivialHyperlat T := (curve_separates ev ht).trivial
#print axioms IBWS.theoremInterpolation
#print axioms IBWS.Interp.curve_separates_direct
#print axioms IBWS.Interp.Direct.unique
#print axioms IBWS.Interp.Direct.separated
#print axioms IBWS.Interp.Direct.get_growth
#print axioms IBWS.Interp.Direct.finish
#print axioms IBWS.Interp.curve_separates
#print axioms IBWS.Interp.curve_inverse_asymptotic
#print axioms IBWS.Interp.ev_contradiction
#print axioms IBWS.Interp.kills_space
#print axioms IBWS.Interp.dual_model
#print axioms IBWS.Interp.v_diverges
#print axioms IBWS.Interp.v_monotone
#print axioms IBWS.Interp.v_concave
#print axioms IBWS.Interp.v_ratio
