module

public import IBWS.NoStrong
public import IBWS.Compact

@[expose] public section

/-! # Results on the same witness as the two-point example -/

open Filter
open scoped Topology
namespace IBWS

def FurtherA : Prop :=
  ∃ (P A B W V : ℤ → FibreOp) (T R : ShiftOp),
    SystemA P A B T R ∧ ProductsA W V ∧
    (∀ i, W (i+1) = A i ∘L W i) ∧
    (∀ D : ShiftOp, D ∘L T = T ∘L D →
      blockOp D 0 0 ∈ FibreAlgebra W V ∧
      ∀ i, blockOp D i i = W i ∘L blockOp D 0 0 ∘L V i) ∧
    NoFibreCompact W V ∧ NoCompact T ∧
    (∀ D ∈ FibreAlgebra W V, FiniteDimensional ℂ (LinearMap.range D.toLinearMap) → D = 0) ∧
    (∀ D : ShiftOp, D ∘L T = T ∘L D →
      FiniteDimensional ℂ (LinearMap.range D.toLinearMap) → D = 0) ∧
    ∀ v : Fibre, v ≠ 0 → ∀ u : Fibre,
      (¬ Tendsto (fun i => A i v) atTop (𝓝 u)) ∧
      (¬ Tendsto (fun i => A i v) atBot (𝓝 u))

theorem furtherA : FurtherA := by
  obtain ⟨P,A,B,T,R,h⟩ := theoremA_full
  obtain ⟨W,V,hW⟩ := productsA
  exact ⟨P,A,B,W,V,T,R,h,hW,hW.succ h,
    fun D hd => ⟨block_zero_mem hW h D hd,diagonal hW h D hd⟩, noFibreCompact hW,
    noCompactA h,fun _ => fibre_finiteRank_zero hW,fun _ => commutant_finiteRank_zero h,
    fun _ hv u => ⟨h.no_limit_pos hv u,h.no_limit_neg hv u⟩⟩

end IBWS
