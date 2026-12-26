module

public import IBWS.Spec

@[expose] public section

/-! An edge index starts at zero. Edge `s` goes from radius `s` to radius `s+1`.
Block `j` consists of edges in `[N j, N (j+1))`, with the endpoint `N 0 = 0`
in the applications. -/

open Filter Finset
namespace IBWS

variable {N : ℕ → ℕ} (hN : StrictMono N)

include hN in
theorem exists_block (s : ℕ) : ∃ j, s < N (j + 1) :=
  ⟨s, (Nat.lt_succ_self s).trans_le (hN.id_le (s + 1))⟩

/-- The index of the first block ending strictly after edge index `s`. -/
def block (s : ℕ) : ℕ := Nat.find (exists_block hN s)

theorem block_right (s : ℕ) : s < N (block hN s + 1) :=
  Nat.find_spec (exists_block hN s)

theorem block_le {s j : ℕ} (hs : s < N (j + 1)) : block hN s ≤ j :=
  Nat.find_min' (exists_block hN s) hs

theorem le_block {j s : ℕ} (hs : N j ≤ s) : j ≤ block hN s := by
  have := hN.lt_iff_lt.mp (hs.trans_lt (block_right hN s))
  exact Nat.le_of_lt_succ this

theorem block_left (h0 : N 0 = 0) (s : ℕ) : N (block hN s) ≤ s := by
  by_contra! h
  cases h' : block hN s with
  | zero => rw [h', h0] at h; exact Nat.not_lt_zero _ h
  | succ n =>
    rw [h'] at h
    have := block_le hN h
    omega

theorem block_eq {j s : ℕ} (hl : N j ≤ s) (hr : s < N (j + 1)) : block hN s = j :=
  le_antisymm (block_le hN hr) (le_block hN hl)

theorem block_mono : Monotone (block hN) :=
  fun _ b hab => block_le hN (hab.trans_lt (block_right hN b))

theorem tendsto_block : Tendsto (block hN) atTop atTop :=
  tendsto_atTop.2 fun j => (eventually_ge_atTop (N j)).mono fun _ hs => le_block hN hs

/-- A blockwise constant sum is affine within each block. -/
theorem sum_block {E : Type*} [AddCommMonoid E] (v : ℕ → E) {j n : ℕ}
    (hl : N j ≤ n) (hr : n ≤ N (j + 1)) :
    ∑ s ∈ range n, v (block hN s) =
      (∑ s ∈ range (N j), v (block hN s)) + (n - N j) • v j := by
  induction n, hl using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_range_succ, block_eq hN hk hr, ih (Nat.le_of_succ_le hr),
      Nat.succ_sub hk, succ_nsmul, add_assoc]

end IBWS
