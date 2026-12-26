module

public import IBWS.Oriented
public import IBWS.Geometric

@[expose] public section

/-! # Gram operators of powers of an oriented shift -/

noncomputable section
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℤ} {W : ℤ → Op H} {T : Op (Seq H)}

theorem Oriented.pow_coord (ht : Oriented d W T) (i : ℤ) (m : ℕ) (f : Seq H) :
    (T ^ m) f (i + m*d) = transport (fun k : ℕ => W (i + k*d)) m (f i) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, add_zero, transport]
    rfl
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, ← add_assoc, transport]
    change T ((T ^ m) f) (i + m*d + d) = _
    rw [ht, ih]
    rfl

theorem Oriented.pow_single_at (ht : Oriented d W T) (i : ℤ) (m : ℕ) (v : H) :
    (T ^ m) (lp.single 2 i v) =
      lp.single 2 (i + m*d) (transport (fun k : ℕ => W (i + k*d)) m v) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, add_zero, transport]
    rfl
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, ← add_assoc, transport]
    change T ((T ^ m) (lp.single 2 i v)) = _
    rw [ih, ht.single_next]
    rfl

variable [CompleteSpace H] {a b : ℝ}

/-- The Gram operator preserves each coordinate, acting by the square
of the positive ordered product along the path starting there. -/
theorem oriented_gram (ha : 0 < a) (hw : ∀ i, InBand a b (W i))
    (hc : ∀ i j, Commute (W i) (W j)) (ht : Oriented d W T)
    (i : ℤ) (m : ℕ) (hm : 0 < m) (v : H) :
    (star (T ^ m) * (T ^ m)) (lp.single 2 i v) =
      lp.single 2 i (((geometric (fun k : ℕ => W (i+k*d)) m) ^ m *
        (geometric (fun k : ℕ => W (i+k*d)) m) ^ m) v) := by
  let F := fun k : ℕ => W (i+k*d)
  have hpow : geometric F m ^ m = transport F m :=
    geometric_pow ha (fun _ => hw _) (fun _ _ => hc _ _) m hm
  have hsa := (IsSelfAdjoint.of_nonneg (geometric_nonneg F m)).pow m
  apply ext_inner_left ℂ
  intro f
  change inner ℂ f (ContinuousLinearMap.adjoint (T ^ m) ((T ^ m) (lp.single 2 i v))) =
    inner ℂ f (lp.single 2 i ((geometric F m ^ m) ((geometric F m ^ m) v)))
  rw [ContinuousLinearMap.adjoint_inner_right, ht.pow_single_at, lp.inner_single_right,
    ht.pow_coord, lp.inner_single_right, ← hpow, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]

end IBWS
