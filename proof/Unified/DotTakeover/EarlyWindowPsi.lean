import Unified.DotTakeover.EarlyWindowGeometry
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage chance_int_center chance_meas_center)
open ClosedWindow (chance read_cont)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def sampleCenters : Set ℝ := Icc (-2:ℝ) 2
def spaceMeasure : Measure ℝ := volume.restrict sampleCenters

theorem spaceMeasure_mass : spaceMeasure univ = 4 := by
  unfold spaceMeasure sampleCenters
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
  norm_num

instance : IsFiniteMeasure spaceMeasure := ⟨by rw [spaceMeasure_mass]; finiteness⟩

def barPsi (s k c C : ℝ) (μ : FM) : ℝ :=
  (1/4)*spaceMeasure.real {x | narrow s k c C x μ}

theorem barPsi_nonneg (s k c C : ℝ) (μ : FM) : 0 ≤ barPsi s k c C μ :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem barPsi_le_one (s k c C : ℝ) (μ : FM) : barPsi s k c C μ ≤ 1 := by
  have h := measureReal_mono (μ:=spaceMeasure) (subset_univ {x | narrow s k c C x μ})
  have hsize : spaceMeasure.real univ = 4 := by rw [Measure.real,spaceMeasure_mass]; norm_num
  rw [hsize] at h
  unfold barPsi
  linarith

theorem barPsi_meas {s : ℝ} (hs : 0 < s) (k c C : ℝ) : Measurable (barPsi s k c C) := by
  let S := {p : ℝ × FM | ClosedWindow.read s k p ∈ Icc c C}
  have hS : MeasurableSet S := measurableSet_Icc.preimage (read_cont hs k).measurable
  have hm := (measurable_measure_prodMk_right (μ:=spaceMeasure) hS).ennreal_toReal.const_mul (1/4:ℝ)
  exact hm

theorem barPsi_integral {s : ℝ} (hs : 0 < s) (k c C : ℝ) (Q : ProbabilityMeasure FM) :
    (∫ μ, barPsi s k c C μ ∂Q.toMeasure) = ordinaryRealAverage s k c C Q := by
  let S := {p : ℝ × FM | ClosedWindow.read s k p ∈ Icc c C}
  have hS : MeasurableSet S := measurableSet_Icc.preimage (read_cont hs k).measurable
  let f : ℝ × FM → ℝ := S.indicator (fun _ => 1)
  have mf : Measurable f := measurable_const.indicator hS
  have iF : Integrable f (spaceMeasure.prod Q.toMeasure) := (integrable_const _).indicator hS
  have hf (x : ℝ) : (∫ μ, f (x,μ) ∂Q.toMeasure) = (chance s k x (Icc c C) Q).toReal := by
    have hme : MeasurableSet {μ : FM | ClosedWindow.read s k (x,μ) ∈ Icc c C} :=
      hS.preimage measurable_prodMk_left
    change (∫ μ, ({μ : FM | ClosedWindow.read s k (x,μ) ∈ Icc c C}).indicator (fun _ => (1:ℝ)) μ ∂Q.toMeasure) = _
    rw [integral_indicator hme,setIntegral_const,smul_eq_mul,mul_one,Measure.real]
    rfl
  have hg (μ : FM) : (∫ x, f (x,μ) ∂spaceMeasure) = spaceMeasure.real {x | narrow s k c C x μ} := by
    have hm : MeasurableSet {x : ℝ | ClosedWindow.read s k (x,μ) ∈ Icc c C} :=
      hS.preimage measurable_prodMk_right
    change (∫ x, ({x : ℝ | ClosedWindow.read s k (x,μ) ∈ Icc c C}).indicator (fun _ => (1:ℝ)) x ∂spaceMeasure) = _
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have hswap := integral_integral_swap (f:=fun x μ => f (x,μ)) iF
  simp_rw [hf,hg] at hswap
  unfold barPsi ordinaryRealAverage
  rw [integral_const_mul,← hswap]
  rfl

theorem favorable_spatial_bound {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y : Ω → FM} (mY : Measurable Y) {u k H0 c0 C0 : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) (hc : 0 < c0) (hC : 0 < C0) :
    let c := c0*heatKernel 1 1
    let C := max (Real.sqrt H0*C0) (c+1)
    (∫ x in sampleCenters, Q.real {w | favorable u k H0 c0 C0 x (Y w)}) ≤
      4*(∫ w, barPsi u k c C (Y w) ∂Q) := by
  intro c C
  let L := Q.toProbabilityMeasure.map Y
  have eq (x : ℝ) : Q.real {w | narrow u k c C x (Y w)} = (chance u k x (Icc c C) L).toReal := by
    unfold chance L
    rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
    have me : MeasurableSet {η : FM | ClosedWindow.read u k (x,η) ∈ Icc c C} :=
      measurableSet_Icc.preimage ((read_cont hu k).measurable.comp measurable_prodMk_left)
    rw [Measure.map_apply mY me]
    rfl
  have hInt : Integrable (fun x => (chance u k x (Icc c C) L).toReal) spaceMeasure :=
    chance_int_center hu k c C L
  have h := integral_mono_of_nonneg (μ:=spaceMeasure) (f:=fun x => Q.real {w | favorable u k H0 c0 C0 x (Y w)})
    (ae_of_all _ fun _ => measureReal_nonneg) hInt (ae_of_all _ fun x => by
      change Q.real {w | favorable u k H0 c0 C0 x (Y w)} ≤ (chance u k x (Icc c C) L).toReal
      rw [← eq x]
      exact measureReal_mono (fun w hw => favorable_window hu hH hc hC (Y w) x hw))
  have e := barPsi_integral hu k c C L
  unfold ordinaryRealAverage at e
  rw [show L.toMeasure = Q.map Y by rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure],
    integral_map mY.aemeasurable (barPsi_meas hu k c C).aestronglyMeasurable] at e
  change (∫ x in sampleCenters, Q.real {w | favorable u k H0 c0 C0 x (Y w)}) ≤
    (∫ x in sampleCenters, (chance u k x (Icc c C) L).toReal) at h
  change (∫ w, barPsi u k c C (Y w) ∂Q) = 1/4*(∫ x in sampleCenters, (chance u k x (Icc c C) L).toReal) at e
  linarith only [h,e]

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.barPsi_integral
#print axioms Unified.DotTakeover.EarlyWindow.favorable_spatial_bound
