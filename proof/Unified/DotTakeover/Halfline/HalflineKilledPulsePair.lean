import Unified.DotTakeover.Halfline.HalflineKilledTest
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unified.Mild SHEClosed.Actual.Limit SHEClosed.Actual.Slice
variable {H : Set ℝ} {d : ℝ}
variable {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} [SFinite ν]
def emitKilled (S : Pulse ν) (t x : ℝ) (z : ι) := killed H d (t-S.s z) x (S.y z)*S.w z
def densityKilled (H : Set ℝ) (d : ℝ) (S : Pulse ν) (t x : ℝ) :=
  ∫ z, emitKilled (H:=H) (d:=d) S t x z ∂ν
theorem emit_killed_int (side : H = Ioi d ∨ H = Iio d) (S : Pulse ν) (t : ℝ) :
    Integrable (Function.uncurry (emitKilled (H:=H) (d:=d) S t)) (volume.prod ν) := by
  have hm : Measurable (Function.uncurry (emitKilled (H:=H) (d:=d) S t)) :=
    (km (open_side side).measurableSet d (u:=fun z : ℝ × ι => t-S.s z.2)
      (x:=Prod.fst) (y:=fun z => S.y z.2) (measurable_const.sub (NNReal.continuous_coe.measurable.comp
        (S.time.comp measurable_snd))) measurable_fst (S.site.comp measurable_snd)).mul (S.weight.comp measurable_snd)
  refine (emission_int S t).norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  unfold Function.uncurry emitKilled emission
  obtain ⟨h₁,h₂⟩ := killed_all_bounds side (t-S.s q.2) q.1 (S.y q.2)
  simp only [norm_mul,Real.norm_of_nonneg h₁, Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  rw [← neg_sub (S.y q.2) q.1,heatKernel_neg] at h₂
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

theorem killed_density_int (side : H = Ioi d ∨ H = Iio d) (S : Pulse ν) (t : ℝ) :
    Integrable (densityKilled H d S t) := (emit_killed_int side S t).integral_prod_left

theorem killed_density_pairing (side : H = Ioi d ∨ H = Iio d) (S : Pulse ν) (t : ℝ)
    (f : ℝ →ᵇ ℝ) :
    (∫ x, densityKilled H d S t x * f x) =
      ∫ z, readKilled H d f (t-S.s z) (S.y z) * S.w z ∂ν := by
  have hi := (emit_killed_int side S t).mul_bdd
    (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ (fun _ => f.norm_coe_le_norm _))
  unfold densityKilled
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f:=fun x z => emitKilled (H:=H) (d:=d) S t x z * f x) hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [readKilled,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  unfold emitKilled
  ring

theorem killed_raw_initial (β : FiniteMeasure ℝ) (t x : ℝ) :
    densityKilled H d (Unsmoothed.rawInitial β) t x = seedK H d β (t,x) := by
  unfold densityKilled seedK
  simp [emitKilled,Unsmoothed.rawInitial]

variable {η : Measure Point} {w : Point → ℝ} {T : ℝ≥0}
theorem killed_source_heat (hw : Measurable w) (hi : Integrable (activeValue w 1 T) η)
    {t : ℝ} (ht : t ≤ (T:ℝ)) (x : ℝ) :
    densityKilled H d (source hw hi) t x = killedShot H d η w t x := by
  unfold densityKilled killedShot
  apply integral_congr_ae
  filter_upwards with z
  simp only [emitKilled,source,activeValue,block]
  by_cases hz : z.1 ≤ T
  · simp [hz,indicator]
  · have h0 : ¬ (z.1:ℝ) < t := not_lt.mpr
      (ht.trans (NNReal.coe_le_coe.mpr (le_of_not_ge hz)))
    simp [killed,heatKernel,h0]

theorem killed_source_pair (side : H = Ioi d ∨ H = Iio d) (hw : Measurable w)
    (hi : Integrable (activeValue w 1 T) η) [SFinite η] (f : ℝ →ᵇ ℝ) :
    (∫ x, killedShot H d η w T x * f x) = finiteRead η w (endKilledTest H d T f) := by
  simp_rw [← killed_source_heat hw hi le_rfl]
  rw [killed_density_pairing side]
  unfold finiteRead
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.1 ∈ Ioc 0 T
  · simp [source,activeValue,block,endKilledTest,hz,hz.1]
  · by_cases h0 : 0 < z.1
    · have ht : ¬ (z.1:ℝ) < (T:ℝ) := by
        intro h
        exact hz ⟨h0,(NNReal.coe_lt_coe.mp h).le⟩
      have hp : ¬0 < (T:ℝ)-z.1 := by linarith [le_of_not_gt ht]
      simp [source,activeValue,block,endKilledTest,hz,h0,killed_test_nonpos f hp]
    · simp [source,activeValue,block,endKilledTest,hz,h0]

#print axioms killed_density_pairing
#print axioms killed_raw_initial
#print axioms killed_source_pair
end SHEClosed.Actual.Takeover.Halfline
