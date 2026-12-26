module

public import IBWS.HamidPearcy
public import IBWS.StrongLimit
public import IBWS.FullShift
public import IBWS.PostEV

@[expose] public section

/-! # Independent mathematical statements for the two strong-limit results,
the Hamid–Pearcy application and the analytic implication -/

noncomputable section
open IBWS Filter
open scoped Topology
namespace IBWSRegistry

/-- A nonscalar strong limit along any sequence of powers tending to infinity suffices.
The root is taken after the modulus, including for noninvertible operators. -/
theorem root_criterion {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Op H) (n : ℕ → ℕ) (X : Op H)
    (hn : Tendsto n atTop atTop)
    (hl : ∀ v, Tendsto (fun j => ((CFC.abs (T ^ n j)) ^ ((n j : ℝ)⁻¹)) v) atTop (𝓝 (X v)))
    (hx : ∀ z : ℂ, X ≠ z • (1 : Op H)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ D : Op H, D ∘L T = T ∘L D → ∀ v ∈ M, D v ∈ M := by
  exact strongCriterion H T n X hn hl hx

/-- A right shift with a nonscalar strong limit of its weights at either end. -/
theorem one_end {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℤ → Op H) (T : Op (Seq H)) (X : Op H) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ A i ∧ spectrum ℝ (A i) ⊆ Set.Icc a b)
    (hc : ∀ i j, Commute (A i) (A j)) (ht : ∀ (f : Seq H) i, T f (i+1) = A i (f i))
    (hl : (∀ v, Tendsto (fun i => A i v) atTop (𝓝 (X v))) ∨
          (∀ v, Tendsto (fun i => A i v) atBot (𝓝 (X v))))
    (hx : ∀ z : ℂ, X ≠ z • (1 : Op H)) :
    ∃ M : Submodule ℂ (Seq H), IsClosed (M : Set (Seq H)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ D : Op (Seq H), D ∘L T = T ∘L D → ∀ v ∈ M, D v ∈ M := by
  exact hl.elim (fun h => shift_pos_hyper ha hw hc ht h hx)
    (fun h => shift_neg_hyper ha hw hc ht h hx)

/-- The positive-end limit also identifies the strong limit on the whole Hilbert sum. -/
theorem shift_roots {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℤ → Op H) (T : Op (Seq H)) (X : Op H) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ A i ∧ spectrum ℝ (A i) ⊆ Set.Icc a b)
    (hc : ∀ i j, Commute (A i) (A j)) (ht : ∀ (f : Seq H) i, T f (i+1) = A i (f i))
    (hl : ∀ v, Tendsto (fun i => A i v) atTop (𝓝 (X v))) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) i, Y f i = X (f i)) ∧
      ∀ v, Tendsto (fun n : ℕ => ((CFC.abs (T ^ n)) ^ ((n : ℝ)⁻¹)) v) atTop (𝓝 (Y v)) := by
  exact right_root_limit ha hw hc ht hl

/-- Hamid–Pearcy Problem 4.4. The diagonal acts first and the shift goes left.
All spectral and point-spectrum conditions are retained, as is unitary equivalence. -/
theorem hamid_pearcy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (_hi : ¬ FiniteDimensional ℂ H)
    (θ : ℝ) (P : ℤ → Op H) (p m : Op H) (T : Op (Seq H)) (S : Op H)
    (hθ : 0 < θ) (hlt : θ < 1) (hP : ∀ i, (P i).IsPositive)
    (hs : ∀ i, spectrum ℂ (P i) ⊆ Complex.ofReal '' Set.Icc θ 1)
    (hp : ∀ v, Tendsto (fun n : ℕ => P n v) atTop (𝓝 (p v)))
    (hm : ∀ v, Tendsto (fun n : ℕ => P (-(n:ℤ)) v) atTop (𝓝 (m v)))
    (hsp : ∀ X ∈ ({p,m} : Set (Op H)), spectrum ℂ X = Complex.ofReal '' Set.Icc θ 1)
    (heig : ∀ X ∈ ({p,m} : Set (Op H)), ∀ (z : ℂ) (v : H), v ≠ 0 → X v = z • v →
      z ∈ Complex.ofReal '' Set.Ioo θ 1)
    (hc : ∀ i j, Commute (P i) (P j))
    (ht : ∀ (f : Seq H) i, T f (i-1) = (if i < 0 then P i else if i ≤ 1 then 1 else P (i-1)) (f i))
    (e : H ≃ₗᵢ[ℂ] Seq H) (he : ∀ v, e (S v) = T (e v)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ D : Op H, D ∘L S = S ∘L D → ∀ v ∈ M, D v ∈ M := by
  have h : HPData θ P p m := ⟨hθ,hlt,hP,hs,hp,hm,hsp p (by simp),hsp m (by simp),
    heig p (by simp),heig m (by simp),hc⟩
  apply hamidPearcy H _hi θ P p m h T _ S e he
  simpa only [Oriented, hpWeights, sub_eq_add_neg] using ht

/-- Truncation after the existence of a nonzero one-sided annihilator.
There is no hypothesis on the zeros of its power series. -/
theorem truncation (a : ℕ → ℝ) (F : ℤ → ℂ) (h : ℕ → ℂ)
    (h0 : a 0 = 0) (h1 : 1/2 ≤ a 1)
    (lo : ∀ {n m : ℕ}, 0 < n → n ≤ m → a n * ((m:ℝ)/n)^(0.95:ℝ) ≤ a m)
    (hi : ∀ {n m : ℕ}, 0 < n → n ≤ m → a m ≤ a n * ((m:ℝ)/n)^(0.99:ℝ))
    (hf : ∃ C : ℝ, ∀ n : ℕ, ‖F n‖ ≤ Real.exp (C + n / Real.log (n+2)))
    (hr : ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ n : ℕ, ‖F (-(n:ℤ))‖ ≤ Real.exp (C-p*a n))
    (hn : ∃ j, h j ≠ 0) (hh : ∃ C : ℝ, ∀ j, ‖h j‖ ≤ Real.exp (C+a j))
    (hz : ∀ k : ℤ, HasSum (fun j : ℕ => h j * F (k-j)) 0) : ∀ k, F k = 0 := by
  exact Interp.postEV a F h ⟨h0,h1,lo,hi⟩ hf hr hn hh hz

end IBWSRegistry
