import Unified.ResolveCharge
import Unified.ResolveOccup
import Unified.ResolveGenerator

/-! The nonlinear source uses the exact lag r. Measurability uses a jointly
measurable version only inside the expectation. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Shift Occup


def source {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (s r : ℝ) :=
  ∫ ω, (f.flow r).test (X s.toNNReal ω) *
    price u a j f ((s.toNNReal:ℝ)+r) s.toNNReal ω ∂P

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem Probe.flow_test_cont (f : Probe) (μ : State) :
    Continuous (fun r => (f.flow r).test μ) :=
  (((Mild.pair_heat_cont μ f.f).comp (Real.continuous_sqrt.pow 2)).neg.rexp)

theorem Probe.flow_test_meas (f : Probe) :
    Measurable (fun z : ℝ × State => (f.flow z.1).test z.2) :=
  measurable_uncurry_of_continuous_of_measurable f.flow_test_cont (fun r => (f.flow r).measurable)

namespace Source
theorem meas_field (h : RandomPaths P F a ξ X u) :
    Measurable (fun p : (ℝ × Ω) × ℝ => (u p.1.1.toNNReal p.1.2 p.2 : ℝ)) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono h.predictable (MeasurableSpace.prod_mono
      (predictable_le_ambient F) le_rfl) le_rfl
  exact measurable_coe_nnreal_real.comp (hm.comp
    ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd))

theorem meas_price (h : RandomPaths P F a ξ X u) (j : ℝ) (f : Probe) :
    Measurable (fun p : (ℝ × ℝ) × Ω =>
      price u a j f ((p.1.1.toNNReal:ℝ)+p.1.2) p.1.1.toNNReal p.2) := by
  have hw := f.flow_cont.measurable.comp (show Measurable (fun z : ((ℝ × ℝ) × Ω) × ℝ => (z.1.1.2,z.2)) by fun_prop)
  have hu : Measurable (fun z : ((ℝ × ℝ) × Ω) × ℝ =>
      (u z.1.1.1.toNNReal z.1.2 z.2 : ℝ)) := (meas_field h).comp
    ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)
  simp only [price,add_sub_cancel_left]
  exact (((hw.pow_const a).mul (hu.pow_const j)).stronglyMeasurable.integral_prod_right').measurable
end Source

theorem source_measurable [IsProbabilityMeasure P] (h : RandomPaths P F a ξ X u) (j : ℝ) (f : Probe) :
    Measurable (Function.uncurry (source P X u a j f)) := by
  have hx : Measurable (fun p : (ℝ × ℝ) × Ω => (p.1.2,Occup.read P X (p.1.1,p.2))) :=
    measurable_fst.snd.prodMk ((meas_read h).comp (measurable_fst.fst.prodMk measurable_snd))
  have hm := f.flow_test_meas.comp hx
  convert ((hm.mul (Source.meas_price h j f)).stronglyMeasurable.integral_prod_right'
    (ν:=P)).measurable using 1
  funext p
  apply integral_congr_ae
  filter_upwards [(version_spec h).2] with ω hw
  simp only [Function.comp_def,Occup.read,hw,Pi.mul_apply]

end Unified.Resolve
#print axioms Unified.Resolve.source_measurable
