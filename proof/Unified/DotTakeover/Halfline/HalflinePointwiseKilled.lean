import Unified.DotTakeover.Halfline.HalflineShotMean
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed ProbabilityTheory
variable {H : Set ℝ} {d : ℝ}
theorem killed_shot_sector {k : ℕ} {ν : Measure Point} (hν : Boxes k ν) {t : ℝ≥0}
    (w : Point → ℝ) (hw : ∀ z : Point, ¬ |z.2.1| ≤ (k:ℝ) → w z = 0) (x : ℝ) :
    killedShot H d (history k ν t : Measure Point) w t x = killedShot H d ν w t x := by
  change killedShot H d ((clean k ν).restrict (sector k t)) w _ _ = _
  rw [clean_eq hν,killed_past_shot,killed_past_shot,Measure.restrict_restrict (earlier_meas _),
    inter_comm (earlier (t:ℝ)),← Measure.restrict_restrict (sector_meas k t) (t:=earlier t) (μ:=ν)]
  rw [← integral_indicator (sector_meas k t)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (earlier_meas (t:ℝ))] with z hz
  by_cases h : |z.2.1| ≤ k
  · rw [indicator_of_mem (show z ∈ sector k t from ⟨hz.1,NNReal.coe_lt_coe.mp hz.2,h⟩)]
  simp [hw z h]

open SHEClosed.Actual.Limit SHEClosed.Conditional
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)
  (β : FiniteMeasure ℝ) {γ : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
def killedStage : Paths.Field Ω :=
  killedGenerated (H:=H) (d:=d) (recipe L (SHEClosed.Conditional.Scheme.power (α:=α.val)) hk hg) β D L
local notation "p" => recipe L (SHEClosed.Conditional.Scheme.power (α:=α.val)) hk hg
local notation "v" => killedStage (H:=H) (d:=d) D L β hk hg

theorem killed_stage_pred [F.IsComplete P] (mh : MeasurableSet H) :
    Paths.PredictableField F.predictable v :=
  killed_generated_pred p β D L mh

theorem killed_matching_shot {σ : FiniteMeasure ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {ω : Ω} (hν : Boxes k (observed D L ω)) {T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (ν : Measure Point) (x : ℝ) :
    let M := history k (observed D L ω) T
    killedShot H d ν (marked (SHEClosed.Conditional.Scheme.power (α:=α.val)) γ k v ω) T x =
      killedShot H d ν (strength p (killedField H d p β M)) T x := by
  intro M
  rw [killed_past_shot,killed_past_shot]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (earlier_meas (T:ℝ))] with z hz
  have he : (v z.1 ω z.2.1 : ℝ) = killedField H d p β M z.1 z.2.1 :=
    killed_generated_at p β D L rfl side hb hle hν hs hz.1 (NNReal.coe_lt_coe.mp hz.2).le _
  unfold marked strength
  rw [← he]
  have hr := recipe_coeff L (SHEClosed.Conditional.Scheme.power (α:=α.val)) hk hg z.2.1 (v z.1 ω z.2.1)
  exact congrArg (fun a => killed H d _ _ _ * (a * max z.2.2 0)) hr.symm

theorem pointwise_killed {σ : FiniteMeasure ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {ω : Ω} (hν : Boxes k (observed D L ω)) {T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (hT : 0 < T) (x : ℝ) :
    (v T ω x : ℝ) = seedK H d β (T,x) +
      killedShot H d (observed D L ω) (marked (SHEClosed.Conditional.Scheme.power (α:=α.val)) γ k v ω) T x -
      killedShot H d (select L (intensity α)) (marked (SHEClosed.Conditional.Scheme.power (α:=α.val)) γ k v ω) T x := by
  let M := history k (observed D L ω) T
  have he : (v T ω x : ℝ) = killedField H d p β M T x :=
    killed_generated_at p β D L rfl side hb hle hν hs hT le_rfl x
  have hw (z : Point) (h : ¬ |z.2.1| ≤ (k:ℝ)) : marked (SHEClosed.Conditional.Scheme.power (α:=α.val)) γ k v ω z = 0 := by
    simp [marked,SHEClosed.Conditional.coefficient,h]
  rw [he,← killed_shot_sector hν _ hw,killed_matching_shot D L β hk hg side hb hle hν hs,
    killed_matching_shot D L β hk hg side hb hle hν hs]
  have hm : Measurable (Function.uncurry (killedField H d p β M)) :=
    (killed_field_meas H d p β (open_side side).measurableSet).comp
      (measurable_const.prodMk measurable_id)
  rw [killed_shot_mean p side L _ hm rfl,← recipe_mean L (SHEClosed.Conditional.Scheme.power (α:=α.val)) hk hg]
  exact marked_mild_unweighted p side hb hle rfl hs (NNReal.coe_pos.mpr hT) x

#print axioms killed_stage_pred
#print axioms pointwise_killed
end SHEClosed.Actual.Takeover.Halfline
