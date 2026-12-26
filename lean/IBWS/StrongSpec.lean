module

public import IBWS.Spec
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

@[expose] public section

/-! # Strong limits and compression of the commutant -/
noncomputable section
open Filter
open scoped Topology
namespace IBWS

abbrev Op (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def SOT (A : ℕ → Op H) (X : Op H) : Prop :=
  ∀ v : H, Tendsto (fun j => A j v) atTop (𝓝 (X v))

def Nonscalar (X : Op H) : Prop := ∀ z : ℂ, X ≠ z • (1 : Op H)

def HasHyper (T : Op H) : Prop :=
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    ∀ D : Op H, D ∘L T = T ∘L D → ∀ v ∈ M, D v ∈ M

def PowerBound (A : ℕ → Op H) (n : ℕ → ℕ) (D : Op H) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ j, 0 < n j → ∀ v : H,
    ‖(A j ^ n j) (D v)‖ ≤ K * ‖(A j ^ n j) v‖

def lowWin (a x : ℝ) : ℝ := min 1 (max 0 (a - x))
def highWin (b x : ℝ) : ℝ := min 1 (max 0 (x - b))

variable [CompleteSpace H]

def rootPower (V : Op H) (m : ℕ) : Op H :=
  (CFC.abs (V ^ m)) ^ ((m:ℝ)⁻¹)

def StrongCriterion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Op E) (n : ℕ → ℕ) (X : Op E),
    Tendsto n atTop atTop → SOT (fun j => rootPower V (n j)) X → Nonscalar X → HasHyper V

/-- The first n edge operators, later factors acting last. -/
def transport (F : ℕ → Op H) : ℕ → Op H
  | 0 => 1
  | n+1 => F n * transport F n

def meanLog (F : ℕ → Op H) (n : ℕ) : Op H :=
  (n:ℝ)⁻¹ • ∑ r ∈ Finset.range n, CFC.log (F r)

def geometric (F : ℕ → Op H) (n : ℕ) : Op H :=
  NormedSpace.exp (meanLog F n)

/-- A common compact positive spectral interval written over the reals. -/
def InBand (a b : ℝ) (X : Op H) : Prop := 0 ≤ X ∧ spectrum ℝ X ⊆ Set.Icc a b

/-- For d = 1 this is our right shift. For d = -1 this is the order
B D used by Hamid and Pearcy, with the diagonal weight at the input. -/
def Oriented (d : ℤ) (W : ℤ → Op H) (T : Op (Seq H)) : Prop :=
  ∀ (v : Seq H) (i : ℤ), T v (i+d) = W i (v i)

def centralPath (d : ℤ) (W : ℤ → Op H) (n : ℕ) : Op H := W (n*d)

end IBWS
