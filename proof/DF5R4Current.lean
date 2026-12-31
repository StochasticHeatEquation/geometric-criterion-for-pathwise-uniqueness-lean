import DF5R4Delay
import Unified.ResolveDensity
import CriticalZoom

/-! Read the original predictable field from the current state for almost
every delay and spatial coordinate. No fixed-time equality of versions
at jumps is asserted. -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000
open CriticalGeometry

def futurePlane : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0:ℝ))).prod volume

theorem translate_delays (s : ℝ≥0) {p : ℝ≥0 → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), p t.toNNReal) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), p (s+t.toNNReal) := by
  have hd := (measurePreserving_add_left volume (s:ℝ)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioi).mp hp)
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Ioi] with t ht ht'
  have h : 0 < t := ht'
  have e := ht (show 0 < (s:ℝ)+t by positivity)
  rwa [Real.toNNReal_add s.coe_nonneg h.le,Real.toNNReal_coe] at e

theorem height_read {ξ : FiniteMeasure ℝ} {d : ℝ → ℝ≥0}
    (hd : Measurable d) (hr : ξ ∈ Shift.regularMeasures)
    (he : (ξ : Measure ℝ) = Paths.densityMeasure d) :
    ∀ᵐ y ∂volume, Resolve.value ξ y = (d y : ℝ) := by
  have hm : Measurable (Shift.recoveredProfile ξ) := (Shift.recoveredProfile ξ).continuous.measurable
  have hw := (withDensity_eq_iff_of_sigmaFinite hm.coe_nnreal_ennreal.aemeasurable
    hd.coe_nnreal_ennreal.aemeasurable).mp ((Shift.recover_spec hr).symm.trans he)
  exact hw.mono fun y hy => congrArg NNReal.toReal (ENNReal.coe_injective hy)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}

theorem read_current (px : Paths.PathData P F α μ X u) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂futurePlane,
      Resolve.value (X (s+p.1.toNNReal) ω) p.2 = (u (s+p.1.toNNReal) ω p.2 : ℝ) := by
  have hr := Measure.ae_ae_of_ae_prod (Shift.joint_density px)
  have hd := Measure.ae_ae_of_ae_prod (jointCurrent px)
  filter_upwards [hr,hd,px.cadlag] with ω a b c
  have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    Measurable.mono px.predictable (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have atime : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ y ∂volume,
      Resolve.value (X (s+t.toNNReal) ω) y = (u (s+t.toNNReal) ω y : ℝ) := by
    refine translate_delays s (p:=fun r => ∀ᵐ y ∂volume, Resolve.value (X r ω) y = (u r ω y : ℝ)) ?_
    filter_upwards [a,b] with t ht he
    exact height_read (hu.comp ((measurable_const (a:=(t.toNNReal,ω))).prodMk measurable_id)) ht he
  have hu' : Measurable (fun p : ℝ × ℝ => (u (s+p.1.toNNReal) ω p.2 : ℝ)) :=
    (ambientField px.predictable).comp (show Measurable
      (fun p : ℝ × ℝ => ((s+p.1.toNNReal,ω),p.2)) from by fun_prop)
  have hx : Measurable (fun p : ℝ × ℝ => Resolve.value (X (s+p.1.toNNReal) ω) p.2) :=
    Resolve.meas_value.comp ((c.isRightContinuous.measurable.comp
      (measurable_const.add (measurable_real_toNNReal.comp measurable_fst))).prodMk measurable_snd)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hx hu')).mpr atime

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.translate_delays
#print axioms SHEUnified.Group11.Fibre.DF5.translate_delays
#check @SHEUnified.Group11.Fibre.DF5.height_read
#print axioms SHEUnified.Group11.Fibre.DF5.height_read
#check @SHEUnified.Group11.Fibre.DF5.read_current
#print axioms SHEUnified.Group11.Fibre.DF5.read_current
