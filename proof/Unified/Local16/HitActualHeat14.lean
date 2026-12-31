import Unified.Local16.HitRetention14
import Unified.Local16.RegBoundsActual
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {γ a : ℝ}
    {s T U : ℝ≥0} {d : ℝ} {A : Set Ω}

/-- Heat mean subtraction for the two actual mixed paths, using the
accepted original conditional heat measure, not fixed-time densities. -/
theorem actual_gap_heat (hx : Adapted F X) (hy : Adapted F Y)
    (hX : RegularizedBounds.Heat P F μ X u) (hY : RegularizedBounds.Heat P F ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hst : s < T) (hA : MeasurableSet[F s] A) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in A, ∫⁻ y, f y ∂(gapState X Y T ω : Measure ℝ) ∂P) =
      ∫⁻ ω in A, ∫⁻ y, heatBorel ((T:ℝ)-s) f y ∂(gapState X Y s ω : Measure ℝ) ∂P := by
  let L := P.restrict A
  let G := gapState X Y
  have mx (r) : Measurable (X r) := (hx r).mono (F.le r) le_rfl
  have my (r) : Measurable (Y r) := (hy r).mono (F.le r) le_rfl
  have mw (r) : Measurable (G r) :=
    (gap_adapted hx hy ho r).mono (F.le r) le_rfl
  have eq (r) : meanMeasure L (X r) = meanMeasure L (G r) + meanMeasure L (Y r) :=
    mean_add_gap (mx r) (my r) (mw r)
      (ae_restrict_of_ae (ho.mono fun _ h => (Measure.sub_add_cancel_of_le (h r)).symm))
  have fy (r) : IsFiniteMeasure (meanMeasure L (Y r)) :=
    mean_finite (my r) (hY.martingale.integrable r).integrableOn
  have fx : IsFiniteMeasure (meanMeasure L (X s)) :=
    mean_finite (mx s) (hX.martingale.integrable s).integrableOn
  have : IsFiniteMeasure (meanMeasure L (G s)) := isFiniteMeasure_of_le (meanMeasure L (X s)) (by
    rw [eq s]
    exact Measure.le_add_right le_rfl)
  have hfs := fy s
  have hfT := fy T
  have he := hX.conditional hst hA
  have he' : meanMeasure L (Y T) = diffuse ((T:ℝ)-s) (meanMeasure L (Y s)) :=
    hY.conditional hst hA
  change meanMeasure L (X T) = diffuse ((T:ℝ)-s) (meanMeasure L (X s)) at he
  rw [eq T,eq s,diffuse_add,← he'] at he
  have hk := congrArg (fun ρ => ρ - meanMeasure L (Y T)) he
  simp only [Measure.add_sub_cancel] at hk
  rw [← mean_lintegral (mw T) hf,hk,diffuse_lintegral _ _ hf]
  exact mean_lintegral (mw s) (heatBorel_meas _ hf)

theorem actual_normalized_heat (hx : Adapted F X) (hy : Adapted F Y)
    (hX : RegularizedBounds.Heat P F μ X u) (hY : RegularizedBounds.Heat P F ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (hm : Martingale (ratio X Y d) F P)
    (hst : s < T) (hT : T ≤ U) (hA : MeasurableSet[F s] A)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let Q := Bias.law P (ratio X Y d) U
    (∫⁻ ω in A, normalized X Y T f ω ∂Q) =
      ∫⁻ ω in A, normalized X Y s (heatBorel ((T:ℝ)-s) f) ω ∂Q := by
  intro Q
  unfold Q
  rw [project_normalized hx hy ho hd hm hT (F.mono hst.le _ hA) hf,
    project_normalized hx hy ho hd hm (hst.le.trans hT) hA (heatBorel_meas _ hf),
    actual_gap_heat hx hy hX hY ho hst hA hf]

theorem norm_meas (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable[F s] (normalized X Y s f) := by
  have hg : Measurable[F s] (fun ω => (gapState X Y s ω : Measure ℝ)) :=
    measurable_subtypeVal.comp (gap_adapted hx hy ho s)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp hg).inv.mul
      ((Measure.measurable_lintegral hf).comp hg)

theorem norm_one_le (X Y : Paths.Process Ω) (s : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B) (ω : Ω) :
    normalized X Y s (testOne B) ω ≤ 1 := by
  let R := (gapState X Y s ω : Measure ℝ)
  change (R univ)⁻¹ * (∫⁻ z, testOne B z ∂R) ≤ 1
  rw [lintegral_testOne _ hB]
  refine (mul_le_mul_right (measure_mono (subset_univ B)) _).trans ?_
  by_cases h : R univ = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem normalized_retention (X Y : Paths.Process Ω) (s : ℝ≥0)
    {q t R : ℝ} (hq : 0 < q) (ht : 0 ≤ t) (ht' : t ≤ 2*q) (hR : 8 ≤ R) (x : ℝ) (ω : Ω) :
    (1/2 : ℝ≥0∞) * normalized X Y s (testOne (Metric.ball x (R*Real.sqrt q/2))) ω ≤
      normalized X Y s (heatBorel t (testOne (Metric.ball x (3*R*Real.sqrt q/4)))) ω := by
  let G := (gapState X Y s ω : Measure ℝ)
  have hh : (∫⁻ y, (1/2 : ℝ≥0∞) * testOne (Metric.ball x (R*Real.sqrt q/2)) y ∂G) ≤
      ∫⁻ y, heatBorel t (testOne (Metric.ball x (3*R*Real.sqrt q/4))) y ∂G :=
    lintegral_mono (heat_retention_half hq ht ht' hR x)
  have hfin : (1/2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [lintegral_const_mul' _ _ hfin] at hh
  unfold normalized
  rw [← mul_assoc,mul_comm (1/2 : ℝ≥0∞),mul_assoc]
  exact mul_le_mul_right hh _

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.actual_gap_heat
#print axioms SHEG14.FirstHit.actual_normalized_heat
#print axioms SHEG14.FirstHit.norm_one_le
#print axioms SHEG14.FirstHit.normalized_retention
