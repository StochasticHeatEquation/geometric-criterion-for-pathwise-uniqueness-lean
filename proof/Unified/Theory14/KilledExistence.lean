import Unified.Theory14.KilledPower
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Uniform Picard steps and gluing adapted from Theory11.Existence.
Here both the coefficient and the clipped reaction are those of the dual. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


variable {D : Finset ℤ} (P : Model D)

theorem drift_lipschitz (M : ℝ≥0) : ∃ K : ℝ≥0, LipschitzWith K (field P (cut P M)) := by
  obtain ⟨B,hB⟩ := cut_lip P M
  let d := 2 * P.l ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨⟨4 / d + |first P| * B, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hbound : 0 ≤ (4 / d + |first P| * (B : ℝ)) * dist x y := by positivity
  apply (dist_pi_le_iff hbound).mpr
  intro i
  have h0 (k : ℤ) : |outside x k - outside y k| ≤ dist x y := by
    unfold outside
    split
    · rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ _
    · simp
  have hi : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  have ht : |lap P x i - lap P y i| ≤ 4 / d * dist x y := by
    unfold lap
    rw [← sub_div, abs_div, abs_of_nonneg hd, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd
    have hm := abs_le.mp (h0 (i.val - 1))
    have hp := abs_le.mp (h0 (i.val + 1))
    have h := abs_le.mp hi
    apply abs_le.mpr
    constructor <;> linarith
  have hb : |first P * P.e i.val * cut P M (x i) - first P * P.e i.val * cut P M (y i)| ≤
      |first P| * B * dist x y := by
    rcases P.binary i.val i.property with he | he
    · rw [he, mul_zero, zero_mul, zero_mul, sub_zero, abs_zero]
      positivity
    · rw [he, mul_one, ← mul_sub, abs_mul, mul_assoc, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        ((hB.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (dist_le_pi_dist x y i) B.val_nonneg)) (abs_nonneg _)
  rw [Real.dist_eq]
  change |field P (cut P M) x i - field P (cut P M) y i| ≤ (4 / d + |first P| * B) * dist x y
  unfold field
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add ht hb)

variable {P} {M : ℝ≥0} {s u t : ℝ} {x y : ℝ → Grid D}

theorem paste (hs : s ≤ u) (ht : u ≤ t) (hx : segment P (cut P M) s u x)
    (hy : segment P (cut P M) u t y) (he : x u = y u) :
    ∃ z : ℝ → Grid D, z s = x s ∧ segment P (cut P M) s t z := by
  let z : ℝ → Grid D := fun r => if r ≤ u then x r else y r
  have left (r) (h : r ∈ Icc s u) : z r = x r := ite_eq_left h.2
  have right (r) (h : r ∈ Icc u t) : z r = y r := by
    rcases h.1.eq_or_lt with hru | hru
    · subst r
      exact (left u ⟨hs,le_rfl⟩).trans he
    · exact ite_eq_right (not_le.mpr hru)
  have restrictArc {v w : ℝ} {f : ℝ → Grid D} (hf : segment P (cut P M) v w f)
      (hz : ∀ r ∈ Icc v w, z r = f r) : segment P (cut P M) v w z := by
    intro r hr i
    rw [hz r hr]
    exact (hf r hr i).congr_of_mem (fun q hq => congrFun (hz q hq) i) hr
  have hl := restrictArc hx left
  have hr := restrictArc hy right
  refine ⟨z, left s ⟨le_rfl,hs⟩, ?_⟩
  intro r h i
  rcases lt_trichotomy r u with hru | hru | hru
  · apply (hl r ⟨h.1,hru.le⟩ i).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hru)]
      with v hv hvu
    exact ⟨hv.1, le_of_lt hvu⟩
  · subst r
    exact ((hl u ⟨hs,le_rfl⟩ i).union (hr u ⟨le_rfl,ht⟩ i)).mono Icc_subset_Icc_union_Icc
  · apply (hr r ⟨hru.le,h.2⟩ i).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hru)]
      with v hv hvu
    exact ⟨le_of_lt hvu, hv.2⟩

/-- A common time step for all starting vectors. The radius grows with the
initial velocity, so no boundedness hypothesis on initial data is needed. -/
theorem uniform_step (P : Model D) (M : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, s ≤ t → t - s ≤ δ →
      ∀ a : Grid D, ∃ x : ℝ → Grid D, x s = a ∧ segment P (cut P M) s t x := by
  obtain ⟨K,hK⟩ := drift_lipschitz P M
  have hk : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨1 / ((K : ℝ) + 1), by positivity, ?_⟩
  intro s t hst hδ a
  let R : ℝ≥0 := ‖field P (cut P M) a‖₊
  let L : ℝ≥0 := (K + 1) * R
  have hpic : IsPicardLindelof (fun _ : ℝ => field P (cut P M))
      (⟨s,le_rfl,hst⟩ : Icc s t) a R 0 L K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ b hb
      have hdist := (hK.dist_le_mul b a).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hb) K.val_nonneg)
      calc
        _ ≤ dist (field P (cut P M) b) (field P (cut P M) a) + ‖field P (cut P M) a‖ := by
          simpa only [dist_zero_right] using dist_triangle (field P (cut P M) b) (field P (cut P M) a) 0
        _ ≤ (K : ℝ) * R + R := add_le_add hdist le_rfl
        _ = (L : ℝ) := by simp [L, add_mul]
    · change (L : ℝ) * max (t - s) (s - s) ≤ (R : ℝ) - ↑(0 : ℝ≥0)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hst), NNReal.coe_zero, sub_zero]
      calc
        _ ≤ (L : ℝ) * (1 / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδ L.val_nonneg
        _ = R := by
          simp only [L, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
          rw [mul_comm _ (R : ℝ), mul_assoc, mul_one_div, div_self hk.ne', mul_one]
  obtain ⟨x,hx,hd⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x,hx,fun v hv => hasDerivWithinAt_pi.mp (hd v hv)⟩

theorem segment_exists (P : Model D) (M : ℝ≥0) (hst : s ≤ t) (a : Grid D) :
    ∃ x : ℝ → Grid D, x s = a ∧ segment P (cut P M) s t x := by
  obtain ⟨δ,hδ,step⟩ := uniform_step P M
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/δ)
  have bound := (div_lt_iff₀ hδ).mp hn
  clear hn
  induction n generalizing t with
  | zero => simp at bound; linarith
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at bound
    by_cases short : t - s ≤ δ
    · exact step s t hst short a
    obtain ⟨f,fa,hf⟩ := ih (t := t - δ) (by linarith) (by linarith)
    obtain ⟨g,gb,hg⟩ := step (t - δ) t (by linarith) (by linarith) (f (t-δ))
    obtain ⟨z,hz,h⟩ := paste (by linarith) (by linarith) hf hg gb.symm
    exact ⟨z,hz.trans fa,h⟩

end Unified.Theory14.Killed
