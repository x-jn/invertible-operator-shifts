module

public import IBWS.Dimension
public import IBWS.WeightsA
public import IBWS.Multiplier
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

/-! # The fibre algebra and its midpoint projections -/
noncomputable section
namespace IBWS

abbrev FibreOp := Fibre →L[ℂ] Fibre
abbrev ShiftOp := Space →L[ℂ] Space

def diagonalA (i : ℤ) (x : X) : ℝ := 256 ^ (hA x i - i)

def mid (k : ℕ) (x : X) : ℝ := if 2^k ≤ (x k).val then 1 else 0

structure ProductsA (W V : ℤ → FibreOp) : Prop where
  mulW : ∀ i, IsMult (W i) (diagonalA i)
  mulV : ∀ i, IsMult (V i) (fun x => (diagonalA i x)⁻¹)
  w0 : W 0 = 1
  v0 : V 0 = 1
  wv : ∀ i, W i ∘L V i = 1
  vw : ∀ i, V i ∘L W i = 1

/-- Uniform boundedness of the conjugates, indexed by all integers. -/
def FibreAlgebra (W V : ℤ → FibreOp) : Set FibreOp :=
  {B | ∃ K : ℝ, ∀ i : ℤ, ‖W i ∘L B ∘L V i‖ ≤ K}

def MidFamily (P : ℕ → FibreOp) : Prop := ∀ k, IsMult (P k) (mid k)

def NoCompact (T : ShiftOp) : Prop :=
  ∀ D : ShiftOp, IsCompactOperator D → D ∘L T = T ∘L D → D = 0

def NoFibreCompact (W V : ℤ → FibreOp) : Prop :=
  ∀ B ∈ FibreAlgebra W V, IsCompactOperator B → B = 0

end IBWS
