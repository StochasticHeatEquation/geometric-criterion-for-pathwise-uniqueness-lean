import Actual.DrivenOrder
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M : Tape} {μ ν : FiniteMeasure ℝ} {d : ℝ}

theorem start_excess (hm : μ.toMeasure ≤ ν.toMeasure) (hd : 0 < d) :
    Excessive (fun t x => HeatStart.evolve ν (t+d) x - HeatStart.evolve μ (t+d) x) := by
  let η : FiniteMeasure ℝ := ⟨ν.toMeasure - μ.toMeasure,
    isFiniteMeasure_of_le _ (Measure.sub_le (μ:=ν.toMeasure))⟩
  have he : (fun t x => HeatStart.evolve ν (t+d) x - HeatStart.evolve μ (t+d) x) =
      fun t x => HeatStart.evolve η (t+d) x := by
    funext t x
    by_cases ht : 0 < t+d
    · have hx : η.toMeasure + μ.toMeasure = ν.toMeasure := Measure.sub_add_cancel_of_le hm
      unfold HeatStart.evolve
      rw [← hx,integral_add_measure (HeatStart.slice_integrable η ht x) (HeatStart.slice_integrable μ ht x),
        add_sub_cancel_right]
    simp [HeatStart.evolve,heatKernel,ht]
  rw [he]
  exact Excessive.start η hd

theorem tape_excess (p : Scheme) (hM : Sparse M)
    (ho : ∀ s, 0 < s → ∀ y, u s y ≤ v s y) :
    Excessive (fun t x => Limit.shot (M : Measure Point) (strength p v) t x -
      Limit.shot (M : Measure Point) (strength p u) t x) := by
  obtain ⟨s,hs⟩ := hM
  let b := fun w z => (M : Measure Point).real {z} *
    ((Ioi (0:ℝ≥0)).indicator (fun _ => strength p w z) z.1)
  have hb (z : Point) : 0 ≤ b v z - b u z := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    by_cases h : 0 < z.1
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right
        ((Joint.evolution p).increasing _ (ho _ (NNReal.coe_pos.mpr h) _)) (le_max_right _ _)
    simp [h]
  have he (w : Profile) : Limit.shot (M : Measure Point) (strength p w) =
      fun t x => ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * b w z := by
    funext t x
    unfold Limit.shot
    have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
    rw [← hh,setIntegral_finset s IntegrableOn.finset]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_eq_mul,mul_left_comm]
  rw [he,he]
  simpa only [mul_sub,Finset.sum_sub_distrib] using
    Excessive.finset s (fun z t x => heatKernel (t-z.1) (x-z.2.1) * (b v z - b u z))
      (fun z => Excessive.point _ _ _ (hb z))

theorem iterate_order (p : Scheme) (hm : μ.toMeasure ≤ ν.toMeasure)
    (hd : 0 < d) (hM : Sparse M) (n : ℕ) (ht : 0 < t) (x : ℝ) :
    iterate p μ d n M t x ≤ iterate p ν d n M t x := by
  induction n generalizing t x with
  | zero => exact le_rfl
  | succ n ih =>
    have hme (ρ : FiniteMeasure ℝ) : Measurable (Function.uncurry
        (forcing p ρ d M (iterate p ρ d n M))) :=
      (forcing_meas p ρ d (iterate_meas p ρ d n)).comp (f:=fun z => (M,z))
        (measurable_const.prodMk measurable_id)
    apply solve_order p (hme μ) (hme ν) _ ht x
    have he := (start_excess hm hd).add (tape_excess p hM
      (u:=iterate p μ d n M) (v:=iterate p ν d n M) (fun _ h => ih h))
    convert he using 1
    funext s y
    simp only [Pi.sub_apply,forcing]
    ring

theorem field_order (p : Scheme) (hm : μ.toMeasure ≤ ν.toMeasure)
    (hd : 0 < d) (hM : Sparse M) (ht : 0 < t) (x : ℝ) :
    field p μ d M t x ≤ field p ν d M t x := by
  obtain ⟨s,hs⟩ := hM
  obtain ⟨n,ha,hb⟩ := ((stabilize p μ d s (hs.mono fun _ h _ => h) ht x).1.and
    (stabilize p ν d s (hs.mono fun _ h _ => h) ht x).1).exists
  rw [← ha,← hb]
  exact iterate_order p hm hd ⟨s,hs⟩ n ht x

end SHEClosed.Actual.Driven
