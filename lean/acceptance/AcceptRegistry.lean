module

import Solution

/-! Call each public mathematical result through the proof entry point. -/

open Filter MeasureTheory IBWS IBWSRegistry
open scoped Topology

#check IBWSRegistry.two_point
#print axioms IBWSRegistry.two_point
example :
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
          (¬ Tendsto (fun i => A i v) atBot (𝓝 u)) :=
  IBWSRegistry.two_point

#check IBWSRegistry.near_identity
#print axioms IBWSRegistry.near_identity
example (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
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
          ∀ n : ℕ, Real.log ‖R ^ n‖ = 2 * ∑ s ∈ Finset.range n, cost s :=
  IBWSRegistry.near_identity ε hε hε1

#check IBWSRegistry.root_criterion
#print axioms IBWSRegistry.root_criterion
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Op H) (n : ℕ → ℕ) (X : Op H)
    (hn : Tendsto n atTop atTop)
    (hl : ∀ v, Tendsto (fun j => ((CFC.abs (T ^ n j)) ^ ((n j : ℝ)⁻¹)) v) atTop (𝓝 (X v)))
    (hx : ∀ z : ℂ, X ≠ z • (1 : Op H)) : HasHyper T :=
  IBWSRegistry.root_criterion T n X hn hl hx

#check IBWSRegistry.one_end
#print axioms IBWSRegistry.one_end
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℤ → Op H) (T : Op (Seq H)) (X : Op H) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ A i ∧ spectrum ℝ (A i) ⊆ Set.Icc a b)
    (hc : ∀ i j, Commute (A i) (A j)) (ht : ∀ (f : Seq H) i, T f (i+1) = A i (f i))
    (hl : (∀ v, Tendsto (fun i => A i v) atTop (𝓝 (X v))) ∨
          (∀ v, Tendsto (fun i => A i v) atBot (𝓝 (X v))))
    (hx : ∀ z : ℂ, X ≠ z • (1 : Op H)) : HasHyper T :=
  IBWSRegistry.one_end A T X a b ha hw hc ht hl hx

#check IBWSRegistry.shift_roots
#print axioms IBWSRegistry.shift_roots
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : ℤ → Op H) (T : Op (Seq H)) (X : Op H) (a b : ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ A i ∧ spectrum ℝ (A i) ⊆ Set.Icc a b)
    (hc : ∀ i j, Commute (A i) (A j)) (ht : ∀ (f : Seq H) i, T f (i+1) = A i (f i))
    (hl : ∀ v, Tendsto (fun i => A i v) atTop (𝓝 (X v))) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) i, Y f i = X (f i)) ∧
      ∀ v, Tendsto (fun n : ℕ => ((CFC.abs (T ^ n)) ^ ((n : ℝ)⁻¹)) v) atTop (𝓝 (Y v)) :=
  IBWSRegistry.shift_roots A T X a b ha hw hc ht hl

#check IBWSRegistry.hamid_pearcy
#print axioms IBWSRegistry.hamid_pearcy
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    (e : H ≃ₗᵢ[ℂ] Seq H) (he : ∀ v, e (S v) = T (e v)) : HasHyper S :=
  IBWSRegistry.hamid_pearcy _hi θ P p m T S hθ hlt hP hs hp hm hsp heig hc ht e he

#check IBWSRegistry.truncation
#print axioms IBWSRegistry.truncation
example (a : ℕ → ℝ) (F : ℤ → ℂ) (h : ℕ → ℂ)
    (h0 : a 0 = 0) (h1 : 1/2 ≤ a 1)
    (lo : ∀ {n m : ℕ}, 0 < n → n ≤ m → a n * ((m:ℝ)/n)^(0.95:ℝ) ≤ a m)
    (hi : ∀ {n m : ℕ}, 0 < n → n ≤ m → a m ≤ a n * ((m:ℝ)/n)^(0.99:ℝ))
    (hf : ∃ C : ℝ, ∀ n : ℕ, ‖F n‖ ≤ Real.exp (C + n / Real.log (n+2)))
    (hr : ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ n : ℕ, ‖F (-(n:ℤ))‖ ≤ Real.exp (C-p*a n))
    (hn : ∃ j, h j ≠ 0) (hh : ∃ C : ℝ, ∀ j, ‖h j‖ ≤ Real.exp (C+a j))
    (hz : ∀ k : ℤ, HasSum (fun j : ℕ => h j * F (k-j)) 0) : ∀ k, F k = 0 :=
  IBWSRegistry.truncation a F h h0 h1 lo hi hf hr hn hh hz

#check IBWSRegistry.bilateral_uniqueness
#print axioms IBWSRegistry.bilateral_uniqueness
example (x a : ℕ → ℝ) (F b : ℤ → ℂ)
    (hx0 : x 0 = 0) (hx1 : 1/2 ≤ x 1)
    (hxlo : ∀ {n m : ℕ}, 0 < n → n ≤ m → x n * ((m:ℝ)/n)^(0.95:ℝ) ≤ x m)
    (hxhi : ∀ {n m : ℕ}, 0 < n → n ≤ m → x m ≤ x n * ((m:ℝ)/n)^(0.99:ℝ))
    (ha0 : a 0 = 0) (ha1 : 1/2 ≤ a 1)
    (halo : ∀ {n m : ℕ}, 0 < n → n ≤ m → a n * ((m:ℝ)/n)^(0.95:ℝ) ≤ a m)
    (hahi : ∀ {n m : ℕ}, 0 < n → n ≤ m → a m ≤ a n * ((m:ℝ)/n)^(0.99:ℝ))
    (hg : ∀ p : ℝ, 0 < p → ∀ᶠ n : ℕ in atTop, p*a n ≤ x n)
    (hz : ∀ k : ℤ, HasSum (fun i : ℤ => F i * b (k-i)) 0) :
    let d (n : ℕ) := (n : ℝ) / Real.log (n+2)
    let w (r : ℕ → ℝ) (i : ℤ) := Real.exp (r (-i).toNat - d i.toNat)
    Summable (fun i : ℤ => (‖F i‖ * w x i)^2) →
    Summable (fun i : ℤ => (‖b i‖ / w a (-i))^2) →
    (∀ i, F i = 0) ∨ (∀ i, b i = 0) :=
  IBWSRegistry.bilateral_uniqueness x a F b hx0 hx1 hxlo hxhi ha0 ha1 halo hahi hg hz

#check IBWSRegistry.interpolation
#print axioms IBWSRegistry.interpolation
example :
    let Y := ℕ → UnitAddCircle
    let digit (y : Y) (j : ℕ) := 2 * (AddCircle.equivIco (1 : ℝ) 0 (y j)).val - 1
    let node (y : Y) (j : ℕ) := (1/1000) * (Real.sqrt 2)^j * digit y j
    let g (y : Y) (t : ℝ) :=
      let u := max 1 t
      let j := Nat.log 2 ⌊u⌋₊
      node y j + ((u - 2^j) / 2^j) * (node y (j+1) - node y j)
    let a (y : Y) (n : ℕ) :=
      if n = 0 then 0 else Real.exp (0.97 * Real.log n + g y (Real.log n))
    let d (n : ℕ) := (n : ℝ) / Real.log (n+2)
    let w (y : Y) (i : ℤ) := Real.exp (a y (-i).toNat - d i.toNat)
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ μ.IsAddHaarMeasure ∧
      let H := Lp ℂ 2 μ
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (A : ℤ → Op H) (T R : Op (Seq H)),
        (∀ i (v : H), ∀ᵐ y ∂μ, (A i v) y = ((w y (i+1) / w y i : ℝ) : ℂ) * v y) ∧
        (∀ i j, A i ∘L A j = A j ∘L A i) ∧
        (∀ i, (A i).IsPositive ∧ (Real.exp (-2) : ℂ) • (1 : Op H) ≤ A i ∧ A i ≤ 1) ∧
        Tendsto (fun i => ‖A i - 1‖) cofinite (𝓝 0) ∧
        (∀ (f : Seq H) (i : ℤ), T f (i+1) = A i (f i)) ∧
        R ∘L T = 1 ∧ T ∘L R = 1 ∧ ‖T‖ ≤ 1 ∧ spectrum ℂ T = {z : ℂ | ‖z‖ = 1} ∧
        StronglyStable T ∧ StronglyStable (ContinuousLinearMap.adjoint T) ∧
        Tendsto (fun n : ℕ => Real.log ‖R ^ n‖ / d n) atTop (𝓝 1) ∧
        TrivialHyperlat T :=
  IBWSRegistry.interpolation
