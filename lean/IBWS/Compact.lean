module

public import IBWS.Compression
public import IBWS.Midpoint
public import IBWS.CompactTest
public import IBWS.Diagonal
public import IBWS.MatrixZero

@[expose] public section

/-! # The two compact-operator exclusions for the first shift -/

namespace IBWS
variable {P A B : ℤ → FibreOp} {T R : ShiftOp} {W V : ℤ → FibreOp}

theorem noFibreCompact (h : ProductsA W V) : NoFibreCompact W V := by
  obtain ⟨E,he⟩ := mid_exists
  intro D hd hc
  exact compact_test he.norm_le he.weak D hc (compression_limit h he hd)

theorem fibre_finiteRank_zero (h : ProductsA W V) {D : FibreOp} (hd : D ∈ FibreAlgebra W V)
    (hr : FiniteDimensional ℂ (LinearMap.range D.toLinearMap)) : D = 0 :=
  noFibreCompact h D hd (finiteRank_compact D hr)

theorem noCompactA (hs : SystemA P A B T R) : NoCompact T := by
  obtain ⟨W,V,h⟩ := productsA
  apply noCompact_of_origin hs
  intro D hc hd v
  have hzero := noFibreCompact h _ (block_zero_mem h hs D hd) (blockOp_compact hc 0 0)
  rw [← blockOp_apply, hzero]
  rfl

theorem commutant_finiteRank_zero (hs : SystemA P A B T R) {D : ShiftOp}
    (hd : D ∘L T = T ∘L D) (hr : FiniteDimensional ℂ (LinearMap.range D.toLinearMap)) :
    D = 0 := noCompactA hs D (finiteRank_compact D hr) hd

end IBWS
