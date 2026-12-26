module

public import IBWS.ConsequencesA
public import IBWS.ConstructionB
public import IBWS.StrongSpec

@[expose] public section

/-! # Two constructions with the entire commutant acting transitively -/

noncomputable section
open Filter
open scoped Topology
namespace IBWSRegistry
open IBWS

/-- Theorem A and §7. The same shift has the two stated norms, dense commutant
orbits and both compactness exclusions. Here W and V are the cumulative
products and their inverses, respectively. -/
theorem two_point :
    ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℂ H) (_c : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (P A B W V : ℤ → Op H) (T R : Op (Seq H)),
        (∀ i, P i ≠ 0 ∧ P i ≠ 1 ∧ P i ∘L P i = P i ∧
          ∀ v w : H, inner ℂ (P i v) w = inner ℂ v (P i w)) ∧
        (∀ i j, P i ∘L P j = P j ∘L P i) ∧
        (∀ i v, A i v = P i v + (65536 : ℂ)⁻¹ • (v - P i v)) ∧
        (∀ i v, B i v = P i v + (65536 : ℂ) • (v - P i v)) ∧
        (∀ i j, A i ∘L A j = A j ∘L A i) ∧
        (∀ i, (A i).IsPositive ∧ (65536 : ℂ)⁻¹ • (1 : Op H) ≤ A i ∧ A i ≤ 1) ∧
        (∀ i, B i ∘L A i = 1 ∧ A i ∘L B i = 1 ∧ ‖A i‖ = 1 ∧ ‖B i‖ = 65536) ∧
        (∀ (f : Seq H) i, T f (i+1) = A i (f i)) ∧
        (∀ (f : Seq H) i, R f i = B i (f (i+1))) ∧
        R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ = 1 ∧ ‖R‖ = 65536 ∧ TrivialHyperlat T ∧
        (∀ f : Seq H, f ≠ 0 → Dense {v | ∃ D : Op (Seq H), D ∘L T = T ∘L D ∧ D f = v}) ∧
        W 0 = 1 ∧ (∀ i, W (i+1) = A i ∘L W i) ∧
        (∀ i, W i ∘L V i = 1 ∧ V i ∘L W i = 1) ∧
        (∀ D : Op H, (∃ K : ℝ, ∀ i, ‖W i ∘L D ∘L V i‖ ≤ K) →
          IsCompactOperator D ∨ FiniteDimensional ℂ (LinearMap.range D.toLinearMap) → D = 0) ∧
        (∀ D : Op (Seq H), D ∘L T = T ∘L D →
          IsCompactOperator D ∨ FiniteDimensional ℂ (LinearMap.range D.toLinearMap) → D = 0) ∧
        ∀ v : H, v ≠ 0 → ∀ u : H,
          (¬ Tendsto (fun i => A i v) atTop (𝓝 u)) ∧
          (¬ Tendsto (fun i => A i v) atBot (𝓝 u)) := by
  obtain ⟨P,A,B,W,V,T,R,h,hw,hrec,_,hc,ht,hfr,htr,hlim⟩ := furtherA
  exact ⟨Fibre,inferInstance,inferInstance,inferInstance,separable_fibre,infinite_fibre,
    P,A,B,W,V,T,R,h.proj,h.pcomm,h.formula,h.inverse,h.acomm,
    fun i => ⟨h.positive i,h.order i⟩,fun i => ⟨h.ba i,h.ab i,h.normA i,h.normB i⟩,
    h.right,h.left,h.rt,h.tr,h.normT,h.normR,h.hyper,h.dense,hw.w0,hrec,
    fun i => ⟨hw.wv i,hw.vw i⟩,
    fun D hd hcfr => hcfr.elim (hc D hd) (hfr D hd),
    fun D hd hctr => hctr.elim (fun hD => ht D hD hd) (htr D hd),hlim⟩

/-- Theorem B. The weights tend to the identity at both ends, and U is the
unweighted right shift. The cost on each block gives an exact formula for
the logarithmic inverse norm at every length. -/
theorem near_identity (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℂ H) (_c : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (A B : ℤ → Op H) (T R U : Op (Seq H)),
        (∀ i j, A i ∘L A j = A j ∘L A i) ∧
        (∀ i, (A i).IsPositive ∧ (Real.exp (-2*ε) : ℂ) • (1 : Op H) ≤ A i ∧ A i ≤ 1) ∧
        (∀ i, B i ∘L A i = 1 ∧ A i ∘L B i = 1) ∧
        Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) ∧
        (∀ (f : Seq H) i, T f (i+1) = A i (f i)) ∧
        (∀ (f : Seq H) i, R f i = B i (f (i+1))) ∧
        R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ 1 ∧
        (∀ (f : Seq H) i, U f (i+1) = f i) ∧ ‖T - U‖ ≤ 1 - Real.exp (-2*ε) ∧
        TrivialHyperlat T ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} ∧
        StronglyStable T ∧ StronglyStable (ContinuousLinearMap.adjoint T) ∧
        (∀ n : ℕ, ε * n / Real.log (n+2) ≤ Real.log ‖R ^ n‖ ∧
          Real.log ‖R ^ n‖ ≤ 40002 * n / Real.log (n+2)) ∧
        ∃ (N : ℕ → ℕ) (cost : ℕ → ℝ), N 0 = 0 ∧ (∀ j, N (j+1) = 2 ^ (2 ^ (j+1) : ℕ)) ∧
          (∀ j s, N j ≤ s → s < N (j+1) → cost s = min ε (10000 / Real.log (N (j+1)))) ∧
          ∀ n : ℕ, Real.log ‖R ^ n‖ = 2 * ∑ s ∈ Finset.range n, cost s := by
  obtain ⟨A,B,T,R,U,h⟩ := modelB hε hε1
  refine ⟨Fibre,inferInstance,inferInstance,inferInstance,separable_fibre,infinite_fibre,
    A,B,T,R,U,h.comm,h.pos,fun i => ⟨h.ba i,h.ab i⟩,h.limit,h.right,h.left,h.rt,h.tr,
    h.contractive,h.unit,h.close,h.sep.trivial,h.circle hε hε1,h.stable,h.costable,
    h.bounds hε hε1,edgeB,costB ε,rfl,fun _ => rfl,?_,h.log_eq hε⟩
  intro j s hl hr
  rw [costB,block_eq edgeB_strict hl hr,cB]

end IBWSRegistry
