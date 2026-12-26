module

public import IBWS.StrongSpec

@[expose] public section

/-! # Compression at the starting coordinate of an oriented shift

An input in coordinate zero travels through the weights at 0, d, 2d, ...
in precisely that order. The same formula reads the corresponding output
coordinate of an arbitrary vector. Together these identities reduce a
commutation relation on the shift space to an estimate on the fibre.
-/

noncomputable section
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℤ} {W : ℤ → Op H} {T : Op (Seq H)}

/-- The 00 block of a bounded operator on the shift space. -/
def centralBlock (D : Op (Seq H)) : Op H :=
  lp.evalCLM ℂ (fun _ : ℤ => H) 2 0 ∘L D ∘L
    lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 0

theorem centralBlock_apply (D : Op (Seq H)) (v : H) :
    centralBlock D v = D (lp.single 2 0 v) 0 := rfl

theorem Oriented.single_next (ht : Oriented d W T) (i : ℤ) (v : H) :
    T (lp.single 2 i v) = lp.single 2 (i+d) (W i v) := by
  apply lp.ext
  funext j
  obtain ⟨k,rfl⟩ : ∃ k : ℤ, j = k+d := ⟨j-d, by omega⟩
  rw [ht]
  by_cases hk : k = i
  · subst k
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hk, map_zero, lp.single_apply_ne _ _ _ (by omega)]

theorem Oriented.pow_central (ht : Oriented d W T) (m : ℕ) (f : Seq H) :
    (T ^ m) f (m*d) = transport (centralPath d W) m (f 0) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, transport]
    rfl
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, transport]
    change T ((T ^ m) f) (m*d+d) = _
    rw [ht, ih]
    rfl

theorem Oriented.pow_single (ht : Oriented d W T) (m : ℕ) (v : H) :
    (T ^ m) (lp.single 2 0 v) = lp.single 2 (m*d) (transport (centralPath d W) m v) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, transport]
    rfl
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, transport]
    change T ((T ^ m) (lp.single 2 0 v)) = _
    rw [ih, ht.single_next]
    rfl

/-- Every member of the commutant has a central block controlled by each
ordered product, with a single bound independent of the length. -/
theorem central_power (ht : Oriented d W T) (D : Op (Seq H)) (hd : D ∘L T = T ∘L D)
    (m : ℕ) (v : H) :
    ‖transport (centralPath d W) m (centralBlock D v)‖ ≤
      ‖D‖ * ‖transport (centralPath d W) m v‖ := by
  have hcomm : Commute D T := hd
  have he : (T ^ m) ∘L D = D ∘L (T ^ m) := (hcomm.pow_right m).eq.symm
  rw [centralBlock_apply, ← ht.pow_central, ← ContinuousLinearMap.comp_apply,
    he, ContinuousLinearMap.comp_apply, ht.pow_single]
  refine (lp.norm_apply_le_norm (by norm_num) _ _).trans ((D.le_opNorm _).trans ?_)
  rw [lp.norm_single (by norm_num)]

end IBWS
