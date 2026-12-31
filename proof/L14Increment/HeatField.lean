import L14Increment.GapRight
import L14Increment.JointVersion
import L14Increment.AveragePass
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 1200

namespace Passage

open SHEClosed.Weighted L14Amplitude

theorem field_mass (hv : Paths.PredictableField F.predictable x) (hl : LocalField P x) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Integrable (fun z => L14Amplitude.mass (field x ω z))
      (Clock.spaceTime T) := by
  filter_upwards [hl] with ω hω T
  have m : Measurable (field x ω) :=
    (field_measurable F hv).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  have h1 : Integrable (fun z => (field x ω z:ℝ)) (Clock.spaceTime T) := by
    refine ⟨(measurable_coe_nnreal_real.comp m).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => NNReal.coe_nonneg (field x ω z))).mpr ?_⟩
    simpa only [ENNReal.ofReal_coe_nnreal] using (hω T).1
  have h2 : Integrable (fun z => (field x ω z:ℝ)^2) (Clock.spaceTime T) := by
    refine ⟨((measurable_coe_nnreal_real.comp m).pow_const (2:ℕ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg (field x ω z:ℝ))).mpr ?_⟩
    simp only [ENNReal.ofReal_pow (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
    exact (hω T).2
  exact h1.add h2

def price_field (i : Option Stable.Index) (γ : ℝ) (x : Paths.Field Ω)
    (f : Resolve.Probe) (r : ℝ) (ω : Ω) (z : ℝ × ℝ) :=
  (f.flow (r-z.1.toNNReal)).f z.2 ^ orderedAlpha i *
    (field x ω z:ℝ)^(orderedAlpha i * γ)

theorem heat_field (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hv : Paths.PredictableField F.predictable x) (hl : LocalField P x)
    (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Integrable (price_field i γ x f r ω) (Clock.spaceTime T) := by
  filter_upwards [field_mass hv hl] with ω hω T
  have m : Measurable (field x ω) :=
    (field_measurable F hv).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  let b := fun z : ℝ × ℝ => (f.flow (r-z.1.toNNReal)).f z.2
  have mb : Measurable b := by
    have me : Measurable (fun z : ℝ × ℝ => (r-(z.1.toNNReal:ℝ),z.2)) := by fun_prop
    have mh := f.flow_cont.measurable.comp me
    simp only [Function.comp_def] at mh
    exact mh
  have he : Energy (Clock.spaceTime T) (fun _ => field x ω) (field x ω) :=
    ⟨fun _ => m,m,fun _ => hω T,hω T,ae_of_all _ (fun _ => tendsto_const_nhds),tendsto_const_nhds⟩
  refine power_integrable i hg (C:=‖f.f‖) he mb ?_
  intro z
  have hp : 0 ≤ b z := (f.flow _).pos _
  exact ⟨hp,(Real.norm_of_nonneg hp).symm.le.trans
    (Mild.heat_bound f.f ((Real.sqrt (r-z.1.toNNReal))^2) z.2)⟩

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.field_mass
#print axioms SHEUnified.L14Increment.Passage.heat_field
