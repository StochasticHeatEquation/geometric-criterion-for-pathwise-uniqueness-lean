import Unified.Local20.SingleData
import Unified.ClockStop
import Unified.TailGood

/-! Source localization by the adapted cumulative mass, with the original
time sections. No joint measurability for the smaller product σ-field
is assumed. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}

def clip (q : Ω → Field) (t : Ω → ℝ≥0) (ω : Ω) : Field :=
  {y : Plane | y.1.toNNReal ≤ t ω}.indicator (q ω)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem clip_meas (hm : Measurable (Function.uncurry q)) {t : Ω → ℝ≥0} (ht : Measurable t) :
    Measurable (Function.uncurry (clip q t)) :=
  hm.indicator (measurableSet_le measurable_snd.fst.real_toNNReal (ht.comp measurable_fst))

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem clip_data (hq : Cap.Density P F q) {t : Ω → ℝ≥0}
    (ht : IsStoppingTime F (fun ω => (t ω : WithTop ℝ≥0))) :
    Cap.Density P F (clip q t) := by
  have hm : Measurable t := by
    apply measurable_of_Iic
    intro s
    change MeasurableSet {ω | t ω ≤ s}
    simpa only [WithTop.coe_le_coe] using (F.le s _ (ht s))
  have hs (ω) : MeasurableSet {y : Plane | y.1.toNNReal ≤ t ω} :=
    measurableSet_le measurable_fst.real_toNNReal measurable_const
  refine ⟨clip_meas hq.meas hm,?_,?_,?_,?_⟩
  · intro s h y
    have he : MeasurableSet[F s] {ω | s ≤ t ω} := by
      simpa only [WithTop.coe_le_coe] using ht.measurableSet_ge s
    simp only [clip,indicator,mem_ofPred_eq,Real.toNNReal_coe]
    exact Measurable.ite he (hq.known s h y) measurable_const
  · filter_upwards [hq.nonneg] with ω hw
    filter_upwards [hw] with z hz
    simp only [clip,indicator]; split <;> simp [hz]
  · exact hq.mass.mono fun ω h => h.indicator (hs ω)
  · exact hq.square.mono fun ω h => h.indicator (hs ω).nullMeasurableSet

def mass (q : Ω → Field) (t : ℝ≥0) (ω : Ω) :=
  ∫⁻ y, ENNReal.ofReal (clip q (fun _ => t) ω y) ∂slab

omit m in
theorem mass_mono (q : Ω → Field) (ω : Ω) : Monotone (fun s => mass q s ω) := by
  intro s t h
  apply lintegral_mono
  intro y
  by_cases hs : y.1.toNNReal ≤ s
  · simp [clip,indicator,hs,hs.trans h]
  · simp [clip,indicator,hs]

omit [F.IsRightContinuous] in
theorem mass_adapted (hq : Cap.Density P F q) : Adapted F (mass q) := by
  intro t
  let g := clip q (fun _ => t)
  have hg : Measurable (Function.uncurry g) := clip_meas hq.meas measurable_const
  have hs : ∀ᵐ y ∂slab, Measurable[F t] (fun ω => g ω y) := by
    filter_upwards [slab_time_ae] with y hy
    by_cases h : y.1.toNNReal ≤ t
    · have h1 : y.1.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hy.2)
      have he := (hq.known y.1.toNNReal h1 y.2).mono (F.mono h) le_rfl
      simpa [g,clip,indicator,h,Real.coe_toNNReal _ hy.1] using he
    · simp [g,clip,indicator,h]
  have hi : ∀ᵐ ω ∂P, Integrable (g ω) slab :=
    hq.mass.mono fun _ h => h.indicator (measurableSet_le measurable_fst.real_toNNReal measurable_const)
  have ht := (adapted_integral hg hs hi).ennreal_ofReal
  intro s h
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (ht h)
  filter_upwards [hi,hq.nonneg] with ω hw hp
  have he : ENNReal.ofReal (∫ y, g ω y ∂slab) = mass q t ω := by
    apply ofReal_integral_eq_lintegral_ofReal hw
    filter_upwards [hp] with z hz
    simp [g,clip,indicator]; split <;> simp [hz]
  simp only [mem_preimage,Function.uncurry,he]

def tick (q : Ω → Field) (ω : Ω) (s : ℝ) :=
  if s ≤ 1 then ∫⁻ x, ENNReal.ofReal (q ω (s,x)) else 0

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem mass_eq (hq : Cap.Density P F q) :
    mass q = fun (t : ℝ≥0) ω => ∫⁻ s in Ioc (0:ℝ) t, tick q ω s := by
  funext t ω
  have hm : Measurable (fun y => ENNReal.ofReal (clip q (fun _ => t) ω y)) :=
    ((clip_meas hq.meas measurable_const).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [mass,Cap.unit_slab,Clock.spaceTime,lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · by_cases ht : s ≤ t <;> by_cases hu : s ≤ 1 <;>
      simp [indicator,hs,ht,hu,clip,tick,Real.toNNReal_le_iff_le_coe]
  · simp [indicator,hs]

end Unified.Local20.Single
