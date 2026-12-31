import Unified.Theory02.Lift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open scoped ENNReal
open MeasureTheory Real Filter Set Topology
namespace CertAnalytic

/-- One-dimensional H¹ in its locally absolutely continuous representative. -/
structure HOne (h : ℝ → ℝ) : Prop where
  ac : ∀ a b, AbsolutelyContinuousOnInterval h a b
  val : MemLp h 2 volume
  slope : MemLp (deriv h) 2 volume

def K (l t u : ℝ) := exp (-l * |u-t|)
def pair (l : ℝ) (h k : ℝ → ℝ) :=
  (∫ u, deriv h u * deriv k u + l^2 * (h u * k u)) / (2*l)

variable {l t u : ℝ}

theorem kernel_left (hu : u < t) : deriv (K l t) u = l * K l t u := by
  have e : K l t =ᶠ[𝓝 u] fun x => exp (l*(x-t)) := by
    filter_upwards [gt_mem_nhds hu] with x hx
    simp [K, abs_of_neg (sub_neg.mpr hx)] <;> ring
  rw [e.deriv_eq, e.eq_of_nhds]
  simpa [mul_comm] using ((((hasDerivAt_id' u).sub_const t).const_mul l).exp).deriv

theorem kernel_right (hu : t < u) : deriv (K l t) u = -l * K l t u := by
  have e : K l t =ᶠ[𝓝 u] fun x => exp (-l*(x-t)) := by
    filter_upwards [lt_mem_nhds hu] with x hx
    simp [K, abs_of_pos (sub_pos.mpr hx)]
  rw [e.deriv_eq, e.eq_of_nhds]
  simpa [mul_comm] using ((((hasDerivAt_id' u).sub_const t).const_mul (-l)).exp).deriv

theorem kernel_lip (hl : 0 < l) (t : ℝ) : LipschitzWith ⟨l,hl.le⟩ (K l t) := by
  have aux (x y : ℝ) : K l t x - K l t y ≤ l * |x-y| := by
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-l*|y-t| - -l*|x-t|)) (exp_pos (-l*|x-t|)).le
    rw [← exp_add, show -l*|x-t| + (-l*|y-t| - -l*|x-t|) = -l*|y-t| by ring] at h
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hl.le) (abs_nonneg (x-t)))
    have d := abs_sub_le y x t
    rw [abs_sub_comm y x] at d
    unfold K
    nlinarith only [h, mul_le_mul_of_nonneg_left d
      (mul_nonneg hl.le (exp_pos (-l*|x-t|)).le),
      mul_le_mul_of_nonneg_left he (mul_nonneg hl.le (abs_nonneg (x-y)))]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  change |K l t x - K l t y| ≤ l * |x-y|
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [abs_sub_comm x y]; exact aux y x⟩

theorem kernel_sq (hl : 0 < l) (t : ℝ) : Integrable (fun u => K l t u ^ 2) := by
  have h₁ : IntegrableOn (fun u => K l t u ^ 2) (Iic t) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (show 0 < 2*l by positivity) t).const_mul
      (exp (-2*l*t))) ?_ measurableSet_Iic
    intro x hx
    simp only [K, abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hx)), pow_two, ← exp_add]
    congr 1
    ring
  have h₂ : IntegrableOn (fun u => K l t u ^ 2) (Ioi t) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (show -2*l < 0 by linarith) t).const_mul
      (exp (2*l*t))) ?_ measurableSet_Ioi
    intro x hx
    simp only [K, abs_of_pos (sub_pos.mpr (mem_Ioi.mp hx)), pow_two, ← exp_add]
    congr 1
    ring
  simpa [Iic_union_Ioi] using (integrableOn_union.mpr ⟨h₁,h₂⟩)

theorem kernel_HOne (hl : 0 < l) (t : ℝ) : HOne (K l t) := by
  have hk := kernel_lip hl t
  refine ⟨fun a b => hk.lipschitzOnWith.absolutelyContinuousOnInterval,
    (memLp_two_iff_integrable_sq hk.continuous.aestronglyMeasurable).mpr (kernel_sq hl t),
    (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).mpr ?_⟩
  refine ((kernel_sq hl t).const_mul (l^2)).congr ?_
  filter_upwards [volume.ae_ne t] with x hx
  change l^2 * K l t x ^ 2 = deriv (K l t) x ^ 2
  rcases lt_or_gt_of_ne hx with h|h
  · rw [kernel_left h, mul_pow]
  · rw [kernel_right h, mul_pow, neg_sq]

theorem boundary {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ a b, (∫ x in a..b, g x) = f b - f a) (t : ℝ) :
    (∫ x in Iic t, g x) = f t ∧ (∫ x in Ioi t, g x) = -f t := by
  have L : Tendsto f atBot (𝓝 (f t - ∫ x in Iic t, g x)) := by
    refine ((intervalIntegral_tendsto_integral_Iic t hg.integrableOn tendsto_id).const_sub
      (f t)).congr' ?_
    filter_upwards with x
    simp [h, sub_sub_cancel]
  have R : Tendsto f atTop (𝓝 ((∫ x in Ioi t, g x) + f t)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi t hg.integrableOn tendsto_id).add_const
      (f t)).congr' ?_
    filter_upwards with x
    simp [h]
  have A : IntegrableAtFilter f atBot := ⟨Iic t,Iic_mem_atBot _,hf.integrableOn⟩
  have B : IntegrableAtFilter f atTop := ⟨Ici t,Ici_mem_atTop _,hf.integrableOn⟩
  have hA := A.eq_zero_of_tendsto (by
    intro s hs
    obtain ⟨b,hb⟩ := mem_atBot_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Iic (a := b)]
    exact measure_mono hb) L
  have hB := B.eq_zero_of_tendsto (by
    intro s hs
    obtain ⟨b,hb⟩ := mem_atTop_sets.mp hs
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact measure_mono hb) R
  constructor <;> linarith

theorem reproduce (hl : 0 < l) (t : ℝ) {h : ℝ → ℝ} (hh : HOne h) :
    pair l h (K l t) = h t := by
  have hk := kernel_HOne hl t
  let g := fun x => deriv h x * K l t x + h x * deriv (K l t) x
  let F := fun x => deriv h x * deriv (K l t) x + l^2 * (h x * K l t x)
  have hi : Integrable g := (hh.slope.integrable_mul hk.val).add
    (hh.val.integrable_mul hk.slope)
  have hj : Integrable F := (hh.slope.integrable_mul hk.slope).add
    ((hh.val.integrable_mul hk.val).const_mul (l^2))
  obtain ⟨A,B⟩ := boundary (f := fun x => h x * K l t x)
    (hh.val.integrable_mul hk.val) hi
    (fun a b => (hh.ac a b).integral_deriv_mul_eq_sub (hk.ac a b)) t
  have L : (∫ x in Iic t, F x) = l * ∫ x in Iic t, g x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae (s := Iic t) (volume.ae_ne t)] with x hx hn
    unfold F g
    rw [kernel_left (lt_of_le_of_ne (mem_Iic.mp hx) hn)]
    ring
  have R : (∫ x in Ioi t, F x) = -l * ∫ x in Ioi t, g x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold F g
    rw [kernel_right (mem_Ioi.mp hx)]
    ring
  change (∫ x, F x) / (2*l) = h t
  rw [← integral_add_compl measurableSet_Iic hj, compl_Iic, L, R, A, B]
  simp only [K, sub_self, abs_zero, mul_zero, exp_zero, mul_one]
  field_simp
  <;> ring

theorem exponential_kernel_reproducing (hl : 0 < l) (t : ℝ) :
    HOne (K l t) ∧ Real.sqrt (pair l (K l t) (K l t)) = 1 ∧
      ∀ h, HOne h → pair l h (K l t) = h t := by
  have hk := kernel_HOne hl t
  refine ⟨hk, ?_, fun _ hh => reproduce hl t hh⟩
  rw [reproduce hl t hk]
  simp [K]

#print axioms exponential_kernel_reproducing
end CertAnalytic

