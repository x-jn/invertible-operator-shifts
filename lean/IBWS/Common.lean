module

public import IBWS.Spec
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/- Interfaces used by both block constructions. -/
noncomputable section
open MeasureTheory
namespace IBWS

abbrev q (k : ℕ) : ℕ := 2^(k+1)
abbrev X := (k : ℕ) → ZMod (q k)
abbrev H₂ {α : Type} [MeasurableSpace α] (μ : Measure α) := Lp ℂ 2 μ
abbrev V₂ {α : Type} [MeasurableSpace α] (μ : Measure α) := Seq (H₂ μ)

def CrossingA (h g : ℤ → ℤ) : Prop :=
  ∀ N : ℕ, ∃ L M : ℕ, N ≤ M ∧ 16*L ≤ M ∧
    (∀ i : ℤ, |i| ≤ (M : ℤ) → |i| - 2 * (L : ℤ) ≤ h i) ∧
    (∀ i : ℤ, |i| ≤ (M : ℤ) → g i ≤ 2 * (L : ℤ) - |i|) ∧
    ∀ i : ℤ, (M : ℤ) ≤ |i| → 2*(M : ℤ) - 4*(L : ℤ) ≤ h i - g i

structure ConvPair (w v : ℤ → ℝ) (F b : ℤ → ℂ) : Prop where
  nonzero : ∃ a d, F a * b d ≠ 0
  zero : ∀ p : ℤ, HasSum (fun i : ℤ => F i * b (p-i)) 0
  bound : ∃ C : ℝ, 0 < C ∧ (∀ i, ‖F i‖ * w i ≤ C) ∧ (∀ i, ‖b i‖ / v (-i) ≤ C) ∧
    ∀ p : ℤ, Summable (fun i => ‖F i‖ * w i * (‖b (p-i)‖ / v (i-p))) ∧
      (∑' i, ‖F i‖ * w i * (‖b (p-i)‖ / v (i-p))) ≤ C

def Separates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : Prop :=
  ∀ f u : E, f ≠ 0 → u ≠ 0 → ∃ C : E →L[ℂ] E, C ∘L T = T ∘L C ∧ inner ℂ u (C f) ≠ 0

def Late (x y : X) (m : ℕ) : Prop := ∀ k ≥ m, (x k).val = (y k).val + 1

def UniformWeights {α : Type} [MeasurableSpace α] (w : α → ℤ → ℝ) : Prop :=
  (∀ x i, 0 < w x i) ∧ (∀ i, Measurable fun x => w x i) ∧
  ∃ L : ℝ, 0 < L ∧ ∀ x i, w x (i+1) ≤ L * w x i ∧ w x i ≤ L * w x (i+1)

def Realizes {α : Type} [MeasurableSpace α] {μ : Measure α}
    (T : V₂ μ →L[ℂ] V₂ μ) (w : α → ℤ → ℝ) (s : ℝ) : Prop :=
  ∀ (f : V₂ μ) (i : ℤ), ∀ᵐ x ∂μ, (T f (i+1)) x =
    ((s * w x (i+1) / w x i : ℝ) : ℂ) * (f i) x

end IBWS
