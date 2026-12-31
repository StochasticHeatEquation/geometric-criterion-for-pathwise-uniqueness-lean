import Unified.LinearInputs16.SineComplete
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10

def angle (a b y : ℝ) : ℝ := Real.pi * (y-a)/(b-a)
def unangle (a b z : ℝ) : ℝ := a + (b-a)*z/Real.pi

theorem angle_meas (a b : ℝ) : Measurable (angle a b) :=
  (show Continuous (angle a b) by unfold angle; fun_prop).measurable

theorem unangle_meas (a b : ℝ) : Measurable (unangle a b) :=
  (show Continuous (unangle a b) by unfold unangle; fun_prop).measurable

theorem angle_mem {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) :
    angle a b x ∈ Ioo 0 Real.pi := by
  have hp : 0 < b-a := sub_pos.mpr hab
  refine ⟨div_pos (mul_pos Real.pi_pos (sub_pos.mpr hx.1)) hp,?_⟩
  unfold angle
  apply (div_lt_iff₀ hp).mpr
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 a) Real.pi_pos

theorem unangle_angle {a b : ℝ} (hab : a < b) (y : ℝ) : unangle a b (angle a b y) = y := by
  unfold unangle angle
  field_simp [sub_ne_zero.mpr hab.ne',Real.pi_ne_zero]
  ring

theorem angle_mode (a b : ℝ) (n : ℕ) (y : ℝ) :
    Real.sin ((n+1:ℕ)*angle a b y) = dirichletMode a b n y := by
  unfold angle dirichletMode dirichletFreq
  congr 1
  ring

theorem angle_measure_support {a b : ℝ} (hab : a < b) (μ : Measure ℝ)
    (hμ : ∀ᵐ y ∂μ, y ∈ Ioo a b) : ∀ᵐ z ∂μ.map (angle a b), z ∈ Ioo (0:ℝ) Real.pi := by
  apply ae_iff.mpr
  change μ.map (angle a b) (Ioo (0:ℝ) Real.pi)ᶜ = 0
  rw [Measure.map_apply (angle_meas a b) measurableSet_Ioo.compl]
  exact ae_iff.mp (hμ.mono (fun y hy => angle_mem hab hy))

theorem dirichlet_mode_ext {a b : ℝ} (hab : a < b) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ y ∂μ, y ∈ Ioo a b) (hν : ∀ᵐ y ∂ν, y ∈ Ioo a b)
    (h : ∀ n : ℕ, (∫ y, dirichletMode a b n y ∂μ) = ∫ y, dirichletMode a b n y ∂ν) : μ = ν := by
  have hM : IsFiniteMeasure (μ.map (angle a b)) := ⟨by rw [Measure.map_apply (angle_meas a b) MeasurableSet.univ,preimage_univ]; exact measure_lt_top μ _⟩
  have hN : IsFiniteMeasure (ν.map (angle a b)) := ⟨by rw [Measure.map_apply (angle_meas a b) MeasurableSet.univ,preimage_univ]; exact measure_lt_top ν _⟩
  have hm : μ.map (angle a b) = ν.map (angle a b) := by
    apply sine_moment_ext _ _ (angle_measure_support hab μ hμ) (angle_measure_support hab ν hν)
    intro n
    have hm : Measurable (fun z : ℝ => Real.sin ((n+1:ℕ)*z)) :=
      Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)
    rw [integral_map (angle_meas a b).aemeasurable hm.aestronglyMeasurable,
      integral_map (angle_meas a b).aemeasurable hm.aestronglyMeasurable]
    simp only [angle_mode,h]
  have he := congrArg (Measure.map (unangle a b)) hm
  rw [Measure.map_map (unangle_meas a b) (angle_meas a b),
    Measure.map_map (unangle_meas a b) (angle_meas a b)] at he
  have hid : unangle a b ∘ angle a b = id := funext (unangle_angle hab)
  rw [hid,Measure.map_id,Measure.map_id] at he
  exact he

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.dirichlet_mode_ext
