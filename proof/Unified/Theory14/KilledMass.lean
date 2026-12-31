import Unified.Theory14.KilledOrder
import Unified.Theory14.KilledExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Boundary accounting in subtype coordinates, following Theory13.Mass. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed

variable {D : Finset ℤ} {L : Model D} {b : ℝ → ℝ} {s t r : ℝ} {x y : ℝ → Grid D}

theorem outside_sum (x : Grid D) (k : ℤ) :
    outside x k = ∑ j : ↥D, if k = j.val then x j else 0 := by
  by_cases h : k ∈ D
  · rw [Finset.sum_eq_single (⟨k,h⟩ : ↥D)]
    · simp [outside,h]
    · intro j _ hn
      exact ite_eq_right (fun he => hn (Subtype.ext he.symm))
    · simp
  · have hn (j : ↥D) : k ≠ j.val := fun he => h (he.symm ▸ j.property)
    simp [outside,h,hn]

theorem translate (x : Grid D) (k : ℤ) :
    ∑ i : ↥D, outside x (i.val + k) =
      ∑ j : ↥D, if j.val - k ∈ D then x j else 0 := by
  simp_rw [outside_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val - k ∈ D
  · rw [Finset.sum_eq_single (⟨j.val-k,h⟩ : ↥D)]
    · simp [h]
    · intro i _ hn
      exact ite_eq_right (fun he => hn (Subtype.ext (eq_sub_iff_add_eq.mpr he)))
    · simp
  · have hn (i : ↥D) : i.val + k ≠ j.val := fun he =>
      h ((eq_sub_iff_add_eq.mpr he : i.val = j.val - k) ▸ i.property)
    simp [h,hn]

theorem boundary (L : Model D) (x : Grid D) :
    ∑ i, lap L x i = ∑ i : ↥D, ((if i.val + 1 ∈ D then x i else 0) +
      (if i.val - 1 ∈ D then x i else 0) - 2 * x i) / (2 * L.l ^ 2) := by
  simp only [lap,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [translate x 1]
  have h := translate x (-1)
  simp only [← sub_eq_add_neg,sub_neg_eq_add] at h
  rw [h]

theorem dissipative (L : Model D) (hb : ∀ u, 0 ≤ b u) {a : Grid D} (ha : 0 ≤ a) :
    ∑ i, field L b a i ≤ 0 := by
  unfold field
  rw [Finset.sum_sub_distrib,boundary]
  apply sub_nonpos.mpr
  apply le_trans (b := 0)
  · refine Finset.sum_nonpos fun i _ => div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have hi : 0 ≤ a i := ha i
    split_ifs <;> linarith
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (first_nonneg L) (indicator_nonneg L i)) (hb _)

theorem segment.decreasing (hx : segment L b s t x) (hb : ∀ u, 0 ≤ b u)
    (hp : ∀ u ∈ Icc s t, 0 ≤ x u) : AntitoneOn (fun u => ∑ i, x u i) (Icc s t) := by
  have hd (u) (hu : u ∈ Icc s t) :
      HasDerivWithinAt (fun v => ∑ i, x v i) (∑ i, field L b (x u) i) (Icc s t) u :=
    HasDerivWithinAt.fun_sum (A := fun i v => x v i) fun i _ => hx u hu i
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
    (fun _ hu => dissipative L hb (hp _ (interior_subset hu)))

theorem power_zero (L : Model D) : power L 0 = 0 := by
  simp only [power,max_self,Real.zero_rpow (zero_lt_one.trans L.hα).ne']

theorem power_nonneg (L : Model D) (u : ℝ) : 0 ≤ power L u :=
  Real.rpow_nonneg (le_max_right _ _) _

/-- Use B = initial mass divided by the mesh. The solution stays below B
on the entire closed interval, including the case B = 0. -/
theorem exists_power (L : Model D) (hst : s ≤ t) {a : Grid D} (ha : 0 ≤ a) :
    ∃ x : ℝ → Grid D, x s = a ∧ segment L (power L) s t x := by
  let B : ℝ≥0 := ⟨∑ i, a i,Finset.sum_nonneg fun i _ => ha i⟩
  obtain ⟨x,he,hx⟩ := segment_exists L B hst a
  have hp := fun u (hu : u ∈ Icc s t) =>
    hx.pos (cut_mono L B) (cut_zero L B) (show 0 ≤ x s by rwa [he]) hu
  have hd := hx.decreasing (fun _ => Real.rpow_nonneg
    (le_min (le_max_right _ _) B.coe_nonneg) _) hp
  refine ⟨x,he,fun u hu i => ?_⟩
  have hb : x u i ≤ (B : ℝ) := by
    apply le_trans (Finset.single_le_sum (fun j _ => hp u hu j) (Finset.mem_univ i))
    change ∑ j, x u j ≤ ∑ j, a j
    simpa only [he] using hd (left_mem_Icc.mpr hst) hu hu.1
  have hc : cut L B (x u i) = power L (x u i) := by
    rw [cut,power,min_eq_left (max_le hb B.coe_nonneg)]
  simpa only [field,hc] using hx u hu i

end Unified.Theory14.Killed
