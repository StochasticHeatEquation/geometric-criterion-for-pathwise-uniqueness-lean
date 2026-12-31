import Actual.Driven
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}

structure Excessive (H : Profile) : Prop where
  pos : ∀ t, 0 < t → ∀ x, 0 ≤ H t x
  space : ∀ t r, r ∈ Ioo 0 t → ∀ x, Integrable fun y => heatKernel (t-r) (x-y) * H r y
  le : ∀ t r, r ∈ Ioo 0 t → ∀ x, smoothed H t x r ≤ H t x

theorem Excessive.add (hu : Excessive u) (hv : Excessive v) :
    Excessive (fun t x => u t x + v t x) := by
  refine ⟨fun t ht x => add_nonneg (hu.pos t ht x) (hv.pos t ht x),?_,?_⟩
  · intro t r hr x
    simp_rw [mul_add]
    exact (hu.space t r hr x).add (hv.space t r hr x)
  intro t r hr x
  unfold smoothed
  simp_rw [mul_add]
  rw [integral_add (hu.space t r hr x) (hv.space t r hr x)]
  exact add_le_add (hu.le t r hr x) (hv.le t r hr x)

theorem Excessive.finset {ι : Type*} (s : Finset ι) (a : ι → Profile)
    (ha : ∀ i, Excessive (a i)) : Excessive fun t x => ∑ i ∈ s, a i t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ _ => le_rfl,fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [smoothed]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

theorem Excessive.point (s z b : ℝ) (hb : 0 ≤ b) :
    Excessive (fun t x => heatKernel (t-s) (x-z) * b) := by
  refine ⟨fun _ _ _ => mul_nonneg (heatKernel_nonneg _ _) hb,?_,?_⟩
  · intro t r hr x
    by_cases hs : s < r
    · simp_rw [← mul_assoc]
      exact (integrable_heatKernel_mul_heatKernel (sub_pos.mpr hr.2) (sub_pos.mpr hs) x z).mul_const b
    simp [heatKernel,mt sub_pos.mp hs]
  intro t r hr x
  by_cases hs : s < r
  · unfold smoothed
    simp_rw [← mul_assoc]
    rw [integral_mul_const,integral_heatKernel_mul_heatKernel (sub_pos.mpr hr.2) (sub_pos.mpr hs),
      sub_add_sub_cancel]
  · have hz : ∀ y, heatKernel (r-s) (y-z) = 0 := fun _ => by simp [heatKernel,mt sub_pos.mp hs]
    simp only [smoothed,hz,zero_mul,mul_zero,integral_zero]
    exact mul_nonneg (heatKernel_nonneg _ _) hb

theorem Excessive.start (μ : FiniteMeasure ℝ) {d : ℝ} (hd : 0 < d) :
    Excessive (fun t x => HeatStart.evolve μ (t+d) x) := by
  refine ⟨fun t _ => HeatStart.nonneg μ _,?_,?_⟩
  · intro t r hr x
    have hp := sub_pos.mpr hr.2
    exact (HeatStart.integrable μ (add_pos hr.1 hd)).bdd_mul
      ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact heatKernel_le_at_zero hp _)
  · intro t r hr x
    unfold smoothed
    rw [HeatStart.semigroup μ (sub_pos.mpr hr.2) (add_pos hr.1 hd),← add_assoc,sub_add_cancel]

theorem q_le (p : Scheme) (hh : Measurable (Function.uncurry h)) (he : Excessive h) (n : ℕ)
    (ht : 0 < t) (x : ℝ) : q p h n t x ≤ h t x := by
  induction n generalizing t x with
  | zero => exact he.pos _ ht x
  | succ n ih =>
    have hs := source_strip hh (q_good p hh n)
    have hi : IntegrableOn (fun r => Real.exp (-p.C*(t-r)) * (p.C * h t x)) (Ioo 0 t) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    refine (integral_mono_ae (hs.weighted p.Cpos.le t x) hi ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.le t r hr x) p.Cpos.le)
      unfold smoothed
      rw [← integral_const_mul]
      refine integral_mono (hs.space t x r hr) ((he.space t r hr x).const_mul _) ?_
      intro y
      dsimp only
      rw [mul_left_comm p.C]
      apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
      have hg := gain_le p (x:=y) (sub_nonneg.mpr (ih hr.1 y))
      rw [cutoff_zero p.A p.radius] at hg
      unfold src react
      linarith
    · have hi' := damp_affine_integral p.C (h t x) 0 ht
      simp only [zero_mul,add_zero] at hi'
      exact hi'.trans_le (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (he.pos _ ht x)))

theorem solve_nonneg (p : Scheme) (hh : Measurable (Function.uncurry h)) (he : Excessive h)
    (ht : 0 < t) (x : ℝ) : 0 ≤ solve p h t x :=
  sub_nonneg.mpr (ciSup_le (fun n => q_le p hh he n ht x))

theorem solve_past (p : Scheme) (huv : ∀ r, 0 < r → r ≤ t → ∀ x, u r x = v r x)
    (ht : 0 < t) (x : ℝ) : solve p u t x = solve p v t x := by
  have hq (n : ℕ) : ∀ r, 0 < r → r ≤ t → ∀ x, q p u n r x = q p v n r x := by
    induction n with
    | zero => exact fun _ _ _ _ => rfl
    | succ n ih =>
      intro r _ hrt y
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp only [smoothed,src,react,ih s hs.1 (hs.2.le.trans hrt),huv s hs.1 (hs.2.le.trans hrt)]
  unfold solve correction
  simp_rw [huv t ht le_rfl,fun n => hq n t ht le_rfl x]

end SHEClosed.Actual.Driven
