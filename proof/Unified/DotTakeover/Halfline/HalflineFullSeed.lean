import Unified.DotTakeover.Halfline.HalflineDampForcing
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed
theorem heat_profile_meas (μ : FiniteMeasure ℝ) : Measurable (fun z : ℝ × ℝ => HeatStart.evolve μ z.1 z.2) :=
  joint_heat.comp (f:=fun z : ℝ × ℝ => (μ,z.1,z.2)) (by fun_prop)

theorem point_profile_meas (s y a : ℝ) :
    Measurable (fun q : ℝ × ℝ => heatKernel (q.1-s) (q.2-y)*a) := by
  unfold heatKernel
  exact (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const).mul measurable_const

theorem damp_finset {ι : Type*} (s : Finset ι) (u : ι → Driven.Profile) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ a, Excessive (u a)) (hm : ∀ a, Measurable (Function.uncurry (u a))) (t x : ℝ) :
    damp C (fun r y => ∑ a ∈ s, u a r y) t x = ∑ a ∈ s, damp C (u a) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [damp,smoothed]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [damp_add_excessive hC (h a) (Excessive.finset s u h) (hm a)
      (Finset.measurable_sum s (fun i _ => hm i)),ih]

def fullSeed (p : Scheme) (μ : FiniteMeasure ℝ) (M : Tape) (u : Driven.Profile) (q : Plane) :=
  Real.exp (-p.C*q.1)*HeatStart.evolve μ q.1 q.2 +
    ∫ a : Point, Real.exp (-p.C*(q.1-a.1))*heatKernel (q.1-a.1) (q.2-a.2.1) *
      (Ioi (0:ℝ≥0)).indicator (fun _ => strength p u a) a.1 ∂(M : Measure Point)

theorem full_seed_damp (p : Scheme) (μ : FiniteMeasure ℝ) {M : Tape} (hs : Sparse M)
    (u : Driven.Profile) (q : Plane) :
    damp p.C (fun r y => p.C * forcing p μ 0 M u r y) q.1 q.2 =
      forcing p μ 0 M u q.1 q.2 - fullSeed p μ M u q := by
  obtain ⟨s,hs⟩ := hs
  let b := fun z : Point => (M : Measure Point).real {z} *
    ((Ioi (0:ℝ≥0)).indicator (fun _ => strength p u z) z.1)
  have hb (z : Point) : 0 ≤ b z := by
    exact mul_nonneg measureReal_nonneg (indicator_nonneg (fun _ _ => strength_nonneg p u z) _)
  have he : Limit.shot (M : Measure Point) (strength p u) =
      fun t x => ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * b z := by
    funext t x
    unfold Limit.shot
    have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
    rw [← hh,setIntegral_finset s IntegrableOn.finset]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_eq_mul,mul_left_comm]
  have he' : (∫ a : Point, Real.exp (-p.C*(q.1-a.1))*heatKernel (q.1-a.1) (q.2-a.2.1) *
      (Ioi (0:ℝ≥0)).indicator (fun _ => strength p u a) a.1 ∂(M : Measure Point)) =
      ∑ a ∈ s, Real.exp (-p.C*(q.1-a.1))*(heatKernel (q.1-a.1) (q.2-a.2.1)*b a) := by
    have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
    rw [← hh,setIntegral_finset s IntegrableOn.finset]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_eq_mul]
    unfold b
    ring
  let U := fun (z : Point) (r y : ℝ) => p.C * (heatKernel (r-z.1) (y-z.2.1) * b z)
  have hU (z : Point) : Excessive (U z) :=
    excessive_const_mul p.Cpos.le (Excessive.point _ _ _ (hb z))
  have mU (z : Point) : Measurable (Function.uncurry (U z)) :=
    measurable_const.mul (point_profile_meas z.1 z.2.1 (b z))
  simp only [forcing,add_zero,he,fullSeed,he']
  simp_rw [mul_add,Finset.mul_sum]
  have hstart : Excessive (fun r y => HeatStart.evolve μ r y) := by
    simpa only [add_zero] using start_nonneg μ (d:=0) le_rfl
  rw [damp_add_excessive p.Cpos.le (excessive_const_mul p.Cpos.le hstart)
    (Excessive.finset s U hU) (measurable_const.mul (heat_profile_meas μ))
    (Finset.measurable_sum s (fun i _ => mU i)),damp_heat_start μ _ _ _ p.Cpos.le,
    damp_finset s U _ p.Cpos.le hU mU]
  have hpoint (a : Point) : damp p.C (U a) q.1 q.2 =
      heatKernel (q.1-a.1) (q.2-a.2.1)*b a -
      Real.exp (-p.C*(q.1-a.1))*(heatKernel (q.1-a.1) (q.2-a.2.1)*b a) := by
    unfold U
    rw [full_damped_point _ _ _ _ _ _ (NNReal.zero_le_coe)]
    by_cases h : (a.1:ℝ) < q.1
    · simp [h]
    · simp [h,heatKernel]
  simp_rw [hpoint,Finset.sum_sub_distrib]
  ring

#print axioms full_seed_damp
end SHEClosed.Actual.Takeover.Halfline
