module

public import IBWS.StrongSpec

@[expose] public section

/-! # Hamid–Pearcy, Definitions 2.1–2.2 and Problem 4.4

The matrix is the unweighted left shift times the diagonal, in that order.
The diagonal at input 0 and input 1 is the identity. Its remaining entries
are the negative and positive parts of the given sequence. -/

noncomputable section
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def hpWeights (P : ℤ → Op H) (i : ℤ) : Op H :=
  if i < 0 then P i else if i ≤ 1 then 1 else P (i-1)

def PointInside (θ : ℝ) (L : Op H) : Prop :=
  ∀ (z : ℂ) (v : H), v ≠ 0 → L v = z • v → z ∈ Complex.ofReal '' Set.Ioo θ 1

structure HPData (θ : ℝ) (P : ℤ → Op H) (p m : Op H) : Prop where
  pos : 0 < θ
  lt : θ < 1
  positive : ∀ i, (P i).IsPositive
  band : ∀ i, spectrum ℂ (P i) ⊆ Complex.ofReal '' Set.Icc θ 1
  plus : SOT (fun n : ℕ => P n) p
  minus : SOT (fun n : ℕ => P (-(n : ℤ))) m
  plus_spec : spectrum ℂ p = Complex.ofReal '' Set.Icc θ 1
  minus_spec : spectrum ℂ m = Complex.ofReal '' Set.Icc θ 1
  plus_point : PointInside θ p
  minus_point : PointInside θ m
  commute : ∀ i j, Commute (P i) (P j)

/-- Full hypotheses, including the unitary change of Hilbert space. -/
def HP44 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E], ¬ FiniteDimensional ℂ E →
    ∀ (θ : ℝ) (P : ℤ → Op E) (p m : Op E), HPData θ P p m →
    ∀ (T : Op (Seq E)), Oriented (-1) (hpWeights P) T →
    ∀ (S : Op E) (e : E ≃ₗᵢ[ℂ] Seq E), (∀ x, e (S x) = T (e x)) → HasHyper S

end IBWS
