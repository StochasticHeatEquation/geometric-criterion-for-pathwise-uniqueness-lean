import Unified.DotTakeover.OccupationSharedReaders
import Unified.DotTakeover.SampleUpperPoint
import Unified.DotTakeover.SampleUpperBracket
import Unified.DotTakeover.SampleUpperCenterEvent
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.DotTakeover.EarlyWindow (favorable favorable_meas_state sampleTimes sampleCenters)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def observation {Ω : Type*} (X Y : Paths.Process Ω) (h u k bstar H0 c0 C0 C1 R0 : ℝ)
    (Δ : ℝ≥0) (t x : ℝ) (j : ℕ) (w : Ω) : ℝ :=
  (earlySet Y h u k H0 c0 C0 t x∩goodSet Y h u k bstar C1 R0 Δ t x j).indicator
    (fun w => (piMass X Y (sampleTime (v0 h u t) Δ j) (Metric.ball x (R0*Real.sqrt u/4)) w).toReal) w

def readSum {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (X Y : Paths.Process Ω)
    (h u k bstar H0 c0 C0 C1 R0 : ℝ) (Δ : ℝ≥0) (J : ℕ) (p : ℝ×ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, ∫ w, observation X Y h u k bstar H0 c0 C0 C1 R0 Δ p.1 p.2 j w ∂Q

def readEarly {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (Y : Paths.Process Ω)
    (h u k H0 c0 C0 : ℝ) (p : ℝ×ℝ) : ℝ :=
  Q.real (earlySet Y h u k H0 c0 C0 p.1 p.2)

theorem rawBall_meas {A : Type*} [MeasurableSpace A] {z : A → FM} (mz : Measurable z)
    {x : A → ℝ} (mx : Measurable x) (R : ℝ) :
    Measurable (fun p => obs (z p) (Metric.ball (x p) R)) := by
  let κ : Kernel A ℝ := ⟨fun p => (z p).toMeasure,measurable_subtypeVal.comp mz⟩
  let B := {p : A×ℝ | dist (x p.1) p.2 < R}
  have hB : MeasurableSet B := measurableSet_lt ((mx.comp measurable_fst).dist measurable_snd) measurable_const
  have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ:=κ) hB (fun p => (z p).2)
  have he : (fun p => κ p (Prod.mk p ⁻¹' B)) =
      (fun p => (z p).toMeasure (Metric.ball (x p) R)) := by
    ext p
    change (z p).toMeasure (Prod.mk p ⁻¹' B) = _
    congr 1
    ext y
    simp [B,Metric.mem_ball,dist_comm]
  rw [he] at h
  exact h.ennreal_toReal

theorem readEarly_version_meas {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y : Paths.Process Ω} (mY : Measurable (Function.uncurry Y))
    {h u k H0 c0 C0 : ℝ} (hu : 0<u) (hH : 1≤H0) :
    Measurable (readEarly Q Y h u k H0 c0 C0) := by
  let z := fun p : (ℝ×ℝ)×Ω => Y (s1 h u p.1.1) p.2
  have mz : Measurable z := mY.comp (((measurable_fst.fst.sub_const h).add_const u).real_toNNReal.prodMk measurable_snd)
  have mX : Measurable (fun p : (ℝ×ℝ)×Ω => p.1.2) := measurable_fst.snd
  have mh := (ClosedWindow.heat_joint (mul_pos (zero_lt_one.trans_le hH) hu)).measurable.comp (mX.prodMk mz)
  have mb := rawBall_meas mz mX (Real.sqrt u)
  let A := {p : (ℝ×ℝ)×Ω | favorable u k H0 c0 C0 p.1.2 (z p)}
  have mA : MeasurableSet A := (measurableSet_le mh measurable_const).inter (measurableSet_le measurable_const mb)
  let f := A.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator mA
  have he (p : ℝ×ℝ) : (∫ w, f (p,w) ∂Q) = readEarly Q Y h u k H0 c0 C0 p := by
    have he' : (fun w => f (p,w)) = (earlySet Y h u k H0 c0 C0 p.1 p.2).indicator (fun _ => (1:ℝ)) := rfl
    have hs : MeasurableSet (earlySet Y h u k H0 c0 C0 p.1 p.2) := measurable_prodMk_left mA
    rw [he',integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [show readEarly Q Y h u k H0 c0 C0 = (fun p => ∫ w, f (p,w) ∂Q) from funext fun p => (he p).symm]
  exact mf.stronglyMeasurable.integral_prod_right'.measurable


def versionObservation {Ω : Type*} (Y Z : Paths.Process Ω) (h u k bstar H0 c0 C0 C1 R0 : ℝ)
    (Δ : ℝ≥0) (t x : ℝ) (j : ℕ) (w : Ω) : ℝ :=
  (earlySet Y h u k H0 c0 C0 t x∩goodSet Y h u k bstar C1 R0 Δ t x j).indicator
    (fun w => (normalizedMeasure (Z (sampleTime (v0 h u t) Δ j) w) (Metric.ball x (R0*Real.sqrt u/4))).toReal) w

def versionReadSum {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (Y Z : Paths.Process Ω)
    (h u k bstar H0 c0 C0 C1 R0 : ℝ) (Δ : ℝ≥0) (J : ℕ) (p : ℝ×ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, ∫ w, versionObservation Y Z h u k bstar H0 c0 C0 C1 R0 Δ p.1 p.2 j w ∂Q

theorem sampleTime_comp_meas (h u : ℝ) (Δ : ℝ≥0) (j : ℕ) :
    Measurable (fun t => sampleTime (v0 h u t) Δ j) := by
  unfold sampleTime v0
  exact ((measurable_id.sub_const h).add_const (2*u)).real_toNNReal.add_const _

theorem versionObservation_meas {Ω : Type*} [MeasurableSpace Ω] {Y Z : Paths.Process Ω}
    (mY : Measurable (Function.uncurry Y)) (mZ : Measurable (Function.uncurry Z))
    {h u k bstar H0 c0 C0 C1 R0 : ℝ} (hu : 0<u) (hH : 1≤H0) (Δ : ℝ≥0) (j : ℕ) :
    Measurable (fun p : (ℝ×ℝ)×Ω => versionObservation Y Z h u k bstar H0 c0 C0 C1 R0 Δ p.1.1 p.1.2 j p.2) := by
  let ys := fun p : (ℝ×ℝ)×Ω => Y (s1 h u p.1.1) p.2
  let yl := fun p : (ℝ×ℝ)×Ω => Y (sampleTime (v0 h u p.1.1) Δ j) p.2
  let zl := fun p : (ℝ×ℝ)×Ω => Z (sampleTime (v0 h u p.1.1) Δ j) p.2
  have mys : Measurable ys := mY.comp (((measurable_fst.fst.sub_const h).add_const u).real_toNNReal.prodMk measurable_snd)
  have mtime : Measurable (fun p : (ℝ×ℝ)×Ω => sampleTime (v0 h u p.1.1) Δ j) := (sampleTime_comp_meas h u Δ j).comp measurable_fst.fst
  have myl : Measurable yl := mY.comp (mtime.prodMk measurable_snd)
  have mzl : Measurable zl := mZ.comp (mtime.prodMk measurable_snd)
  have mx : Measurable (fun p : (ℝ×ℝ)×Ω => p.1.2) := measurable_fst.snd
  have mh := (ClosedWindow.heat_joint (mul_pos (zero_lt_one.trans_le hH) hu)).measurable.comp (mx.prodMk mys)
  have mb := rawBall_meas mys mx (Real.sqrt u)
  let E := {p : (ℝ×ℝ)×Ω | favorable u k H0 c0 C0 p.1.2 (ys p)}
  have mE : MeasurableSet E := (measurableSet_le mh measurable_const).inter (measurableSet_le measurable_const mb)
  have ml := (ClosedWindow.heat_joint (show 0<2*u by positivity)).measurable.comp (mx.prodMk myl)
  have mbl := rawBall_meas myl mx (R0*Real.sqrt u)
  let G := {p : (ℝ×ℝ)×Ω | obs (yl p) (Metric.ball p.1.2 (R0*Real.sqrt u)) ≤ C1*u^bstar ∧
    HeatStart.evolve (yl p) (2*u) p.1.2 ≤ C1*u^k}
  have mG : MeasurableSet G := (measurableSet_le mbl measurable_const).inter (measurableSet_le ml measurable_const)
  have mp : Measurable (fun p : (ℝ×ℝ)×Ω => (normalizedMeasure (zl p) (Metric.ball p.1.2 (R0*Real.sqrt u/4))).toReal) :=
    ((joint_ball_meas mzl (R0*Real.sqrt u/4)).comp (mx.prodMk measurable_id)).ennreal_toReal
  exact mp.indicator (mE.inter mG)

theorem versionReadSum_meas {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y Z : Paths.Process Ω} (mY : Measurable (Function.uncurry Y)) (mZ : Measurable (Function.uncurry Z))
    {h u k bstar H0 c0 C0 C1 R0 : ℝ} (hu : 0<u) (hH : 1≤H0) (Δ : ℝ≥0) (J : ℕ) :
    Measurable (versionReadSum Q Y Z h u k bstar H0 c0 C0 C1 R0 Δ J) := by
  unfold versionReadSum
  exact Finset.measurable_sum _ fun j _ => ((versionObservation_meas (h:=h) (k:=k) (bstar:=bstar) (c0:=c0) (C0:=C0) (C1:=C1) (R0:=R0) mY mZ hu hH Δ j).stronglyMeasurable.integral_prod_right' (ν:=Q)).measurable

theorem versionObservation_bounds {Ω : Type*} (Y Z : Paths.Process Ω)
    (h u k bstar H0 c0 C0 C1 R0 : ℝ) (Δ : ℝ≥0) (t x : ℝ) (j : ℕ) (w : Ω) :
    0 ≤ versionObservation Y Z h u k bstar H0 c0 C0 C1 R0 Δ t x j w ∧
      versionObservation Y Z h u k bstar H0 c0 C0 C1 R0 Δ t x j w ≤ 1 := by
  unfold versionObservation
  constructor
  · exact indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  · by_cases hmem : w∈earlySet Y h u k H0 c0 C0 t x∩goodSet Y h u k bstar C1 R0 Δ t x j
    · rw [indicator_of_mem hmem]
      apply ENNReal.toReal_mono ENNReal.one_ne_top
      exact (measure_mono (subset_univ _)).trans (normalized_total _)
    · rw [indicator_of_notMem hmem]
      exact zero_le_one

theorem generic_mean_sum_bounds {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (J : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ j w, 0≤f j w ∧ f j w≤1) :
    0≤∑ j ∈ Finset.range J, ∫ w, f j w ∂Q ∧ (∑ j ∈ Finset.range J, ∫ w, f j w ∂Q)≤J := by
  constructor
  · exact Finset.sum_nonneg fun j _ => integral_nonneg fun w => (hf j w).1
  · have h (j : ℕ) : (∫ w, f j w ∂Q) ≤ 1 := by
      by_cases hi : Integrable (f j) Q
      · simpa using integral_mono hi (integrable_const (1:ℝ)) (fun w => (hf j w).2)
      · rw [integral_undef hi]
        norm_num
    calc
      _ ≤ ∑ j ∈ Finset.range J, (1:ℝ) := Finset.sum_le_sum fun j _ => h j
      _ = _ := by simp

theorem versionReadSum_bounds {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y Z : Paths.Process Ω} {h u k bstar H0 c0 C0 C1 R0 : ℝ} (Δ : ℝ≥0) (J : ℕ) (p : ℝ×ℝ) :
    0≤versionReadSum Q Y Z h u k bstar H0 c0 C0 C1 R0 Δ J p ∧
      versionReadSum Q Y Z h u k bstar H0 c0 C0 C1 R0 Δ J p ≤ J :=
  generic_mean_sum_bounds J (fun j w => versionObservation Y Z h u k bstar H0 c0 C0 C1 R0 Δ p.1 p.2 j w)
    (fun j w => versionObservation_bounds Y Z h u k bstar H0 c0 C0 C1 R0 Δ p.1 p.2 j w)

theorem read_version_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} 
    {X Y Y' Z' : Paths.Process Ω}
    (hae : ∀ᵐ w ∂Q, ∀ t, Y' t w = Y t w ∧ Z' t w=gapState X Y t w)
    (h u k bstar H0 c0 C0 C1 R0 : ℝ) (Δ : ℝ≥0) (J : ℕ) :
    readSum Q X Y h u k bstar H0 c0 C0 C1 R0 Δ J = versionReadSum Q Y' Z' h u k bstar H0 c0 C0 C1 R0 Δ J ∧
    readEarly Q Y h u k H0 c0 C0 = readEarly Q Y' h u k H0 c0 C0 := by
  constructor
  · funext p
    unfold readSum versionReadSum
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hae] with w hw
    have he : w∈earlySet Y h u k H0 c0 C0 p.1 p.2 ↔ w∈earlySet Y' h u k H0 c0 C0 p.1 p.2 := by
      simp only [earlySet,mem_setOf_eq,(hw (s1 h u p.1)).1]
    have hg : w∈goodSet Y h u k bstar C1 R0 Δ p.1 p.2 j ↔ w∈goodSet Y' h u k bstar C1 R0 Δ p.1 p.2 j := by
      simp only [goodSet,mem_setOf_eq,(hw (sampleTime (v0 h u p.1) Δ j)).1]
    unfold observation versionObservation
    by_cases hh : w∈earlySet Y h u k H0 c0 C0 p.1 p.2∩goodSet Y h u k bstar C1 R0 Δ p.1 p.2 j
    · rw [indicator_of_mem hh,indicator_of_mem (show w∈earlySet Y' h u k H0 c0 C0 p.1 p.2∩goodSet Y' h u k bstar C1 R0 Δ p.1 p.2 j from ⟨he.mp hh.1,hg.mp hh.2⟩)]
      rw [normalizedMeasure,(hw (sampleTime (v0 h u p.1) Δ j)).2,Measure.smul_apply,smul_eq_mul]
      rfl
    · rw [indicator_of_notMem hh,indicator_of_notMem (show w∉earlySet Y' h u k H0 c0 C0 p.1 p.2∩goodSet Y' h u k bstar C1 R0 Δ p.1 p.2 j from fun h => hh ⟨he.mpr h.1,hg.mpr h.2⟩)]
  · funext p
    unfold readEarly Measure.real
    congr 1
    apply measure_congr
    filter_upwards [hae] with w hw
    simp only [earlySet,mem_setOf_eq,(hw (s1 h u p.1)).1]

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.readEarly_version_meas

#print axioms Unified.DotTakeover.SampleUpper.versionReadSum_meas
#print axioms Unified.DotTakeover.SampleUpper.read_version_eq

