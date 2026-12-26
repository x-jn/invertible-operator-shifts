module

public import IBWS.DirectSpec
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! # Location of the maximum of the tilted logarithmic profile

The real profile is concave on the whole nonnegative half-line. Its tilt
has nonpositive values beyond the exponential cutoff. Testing at four
times the short truncation places every maximum beyond that truncation.
-/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private def profile (x : ℝ) := x / log (x+2)

private def profileDeriv (x : ℝ) :=
  (log (x+2) - x / (x+2)) / log (x+2)^2

private def profileCurvature (x : ℝ) :=
  (2*x - (x+4) * log (x+2)) / ((x+2)^2 * log (x+2)^3)

private theorem deriv_profile {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt profile (profileDeriv x) x := by
  have hu : 0 < x+2 := by linarith
  have hl : 0 < log (x+2) := log_pos (by linarith)
  have hlog := ((hasDerivAt_id' x).add_const 2).log hu.ne'
  convert (hasDerivAt_id' x).div hlog hl.ne' using 1
  · rfl
  unfold profileDeriv
  ring

private theorem deriv_profileDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt profileDeriv (profileCurvature x) x := by
  have hu : 0 < x+2 := by linarith
  have hl : 0 < log (x+2) := log_pos (by linarith)
  have hid := hasDerivAt_id' x
  have hlog := (hid.add_const 2).log hu.ne'
  have hnum := hlog.sub (hid.div (hid.add_const 2) hu.ne')
  convert hnum.div (hlog.pow 2) (pow_ne_zero _ hl.ne') using 1
  · rfl
  simp only [profileCurvature, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

private theorem profileCurvature_nonpos {x : ℝ} (hx : 0 ≤ x) :
    profileCurvature x ≤ 0 := by
  have hl : 0 < log (x+2) := log_pos (by linarith)
  have h := le_log_one_add_of_nonneg (show 0 ≤ x+1 by linarith)
  rw [show 1+(x+1) = x+2 by ring, div_le_iff₀ (by positivity)] at h
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

private theorem peak_segment {s : ℝ} (hs : 0 ≤ s) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    min (d i - s*i) (d k - s*k) ≤ d j - s*j := by
  have hc : ConcaveOn ℝ (Set.Ici 0) profile := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := profileDeriv)
      (f'' := profileCurvature) (convex_Ici _) ?_ ?_ ?_ ?_
    · exact fun _ hx => (deriv_profile hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (deriv_profile (interior_subset hx)).hasDerivWithinAt
    · exact fun _ hx => (deriv_profileDeriv (interior_subset hx)).hasDerivWithinAt
    · exact fun _ hx => profileCurvature_nonpos (interior_subset hx)
  have hf : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => profile x - s*x) :=
    hc.sub ((convexOn_id (convex_Ici _)).smul hs)
  exact hf.ge_on_segment (x := (i:ℝ)) (y := (k:ℝ)) (z := (j:ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Icc_subset_segment ⟨Nat.cast_le.mpr hij, Nat.cast_le.mpr hjk⟩)

private theorem d_upper {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : exp (1/u) ≤ (n:ℝ)+2) :
    d n ≤ u*n := by
  have hl := (le_log_iff_exp_le (by positivity : 0 < (n:ℝ)+2)).mpr hn
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hl).trans_eq
    (by rw [one_div, div_inv_eq_mul, mul_comm])

private theorem peak_test {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/512) (hs : slope t ≤ 2*t) :
    d (short t) < d (4 * short t) - slope t * (4 * short t : ℕ) := by
  let L := short t
  let u := 1/(64*t)
  have hu : 5 ≤ u := (le_div_iff₀ (by positivity : 0 < 64*t)).mpr (by linarith)
  have he : 6 ≤ exp u := by linarith [add_one_le_exp u]
  have hL : (L:ℝ) ≤ exp u := Nat.floor_le (exp_pos u).le
  have hL' : exp u < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (L:ℝ) := by linarith
  have hub : d L ≤ 64*t*L := d_upper (by positivity) (by linarith)
  have hlog : log (((4*L:ℕ):ℝ)+2) ≤ 1/(32*t) := by
    rw [log_le_iff_le_exp (by positivity), show 1/(32*t) = u+u by unfold u; ring, exp_add]
    push_cast
    nlinarith
  have hl : 0 < log (((4*L:ℕ):ℝ)+2) :=
    log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (4*L)])
  have hlb : 32*t*(4*L:ℕ) ≤ d (4*L) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl hlog)
    rw [one_div, div_inv_eq_mul, mul_comm]
  change d L < d (4*L) - slope t * (4*L:ℕ)
  push_cast at hlb ⊢
  linarith only [hub, hlb, mul_pos ht hp, mul_le_mul_of_nonneg_right hs hp.le]

theorem peak_exists : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ K : ℕ, Peak t K := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/512))] with t ht ht'
  change 0 < t at ht
  change t ≤ 1/512 at ht'
  have hp : 0 < 1-t := by linarith
  have hs : t ≤ slope t := by unfold slope; linarith [log_le_sub_one_of_pos hp]
  have hs' : slope t ≤ 2*t := by
    have h : (1-t)⁻¹ ≤ 1+2*t := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    unfold slope
    linarith [one_sub_inv_le_log_of_pos hp]
  have hs0 := ht.le.trans hs
  let N := ⌊exp (1/t)⌋₊
  let f : ℕ → ℝ := fun n => d n - slope t * n
  have hzero : 0 ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.succ_pos _)
  obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image (Finset.range (N+1)) f ⟨0,hzero⟩
  have hbest (n : ℕ) : f n ≤ f K := by
    by_cases hn : n ≤ N
    · exact hmax n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hcut : exp (1/t) < (n:ℝ) := Nat.lt_of_floor_lt (lt_of_not_ge hn)
    have hd : d n ≤ t*n := d_upper ht (by linarith)
    have hnonneg : 0 ≤ f K := by simpa [f, d] using hmax 0 hzero
    exact le_trans (sub_nonpos.mpr (hd.trans
      (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)))) hnonneg
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have htest : d (short t) < f K := (peak_test ht ht' hs').trans_le (hbest _)
    exact htest.not_ge ((sub_le_self _ (mul_nonneg hs0 (Nat.cast_nonneg K))).trans
      (d_profile.mono h.le))
  · exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hK))).trans
      (Nat.floor_le (exp_pos _).le)
  · intro i j hij hjK
    have h := peak_segment hs0 hij hjK
    rwa [min_eq_left (hbest i)] at h
  · intro i j hKi hij
    have h := peak_segment hs0 hKi hij
    rwa [min_eq_right (hbest j)] at h

end IBWS.Interp.Direct
