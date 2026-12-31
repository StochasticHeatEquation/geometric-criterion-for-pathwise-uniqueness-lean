import DS5Sections
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Gaussian unit translation. The information before the change can be
    nontrivial. A field may be fully correlated with the shift coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal
namespace DS5.Gauss
set_option maxHeartbeats 1400000

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X V : Ω → ℝ} {T : Ω → Ω}

def tilt (X : Ω → ℝ) (ω : Ω) := exp (X ω - 1/2)
def normalMoment (r : ℝ) := exp ((r^2 - r)/2)

def densityLaw (P : Measure Ω) (X : Ω → ℝ) (T : Ω → Ω) : Prop :=
  P.map T = P.withDensity (fun ω => ENNReal.ofReal (tilt X ω))

structure Shift (P : Measure Ω) (G : MeasurableSpace Ω) (X : Ω → ℝ) (T : Ω → Ω) : Prop where
  coordinate : Measurable[m] X
  standard : HasLaw X (gaussianReal 0 1) P
  future : Indep (MeasurableSpace.comap X inferInstance) G P
  map : Measurable[m,m] T
  past : ∀ A, MeasurableSet[G] A → T ⁻¹' A =ᵐ[P] A
  density : densityLaw (m:=m) P X T

theorem tilt_meas (h : Measurable X) : Measurable (tilt X) :=
  (h.sub measurable_const).exp

theorem quasi (s : Shift P G X T) : QuasiMeasurePreserving T P P := by
  refine ⟨s.map.aemeasurable,?_⟩
  have law := s.density
  unfold densityLaw at law
  rw [law]
  exact withDensity_absolutelyContinuous _ _

theorem tilt_moment (hm : G ≤ m) (s : Shift P G X T) (r : ℝ) :
    Integrable (fun ω => (tilt X ω)^r) P ∧
    P[(fun ω => (tilt X ω)^r) | G] =ᵐ[P] fun _ => normalMoment r := by
  have e : (fun ω => (tilt X ω)^r) =
      fun ω => exp (-r/2) * exp (r * X ω) := by
    funext ω
    rw [tilt,← Real.exp_mul,← Real.exp_add]
    congr 1
    ring
  have h1 : Integrable (fun ω => exp (r * X ω)) P := by
    have h : Integrable (fun x => exp (r*x)) (P.map X) := by
      rw [s.standard.map_eq]
      exact integrable_exp_mul_gaussianReal r
    exact h.comp_aemeasurable s.coordinate.aemeasurable
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  have ht : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω => (tilt X ω)^r) := ((tilt_meas (m:=MeasurableSpace.comap X inferInstance) hX).pow_const r).stronglyMeasurable
  refine ⟨by rw [e]; exact h1.const_mul _,?_⟩
  have ee : (∫ ω, (tilt X ω)^r ∂P) = normalMoment r := by
    rw [e,integral_const_mul]
    change exp (-r/2) * mgf X P r = _
    rw [mgf_gaussianReal s.standard,← exp_add,normalMoment,NNReal.coe_one]
    congr 1
    ring
  exact (condExp_indep_eq s.coordinate.comap_le hm ht s.future).trans
    (ae_of_all _ fun _ => ee)

/-- Pull a conditional expectation back through the true change of law.
    Only the weighted integrability on the original space is required. -/
theorem pull (hm : G ≤ m) (s : Shift P G X T) (mv : Measurable V)
    (iw : Integrable (fun ω => tilt X ω * V ω) P) :
    Integrable (V ∘ T) P ∧
    P[V ∘ T | G] =ᵐ[P] P[(fun ω => tilt X ω * V ω) | G] := by
  have law := s.density
  unfold densityLaw at law
  have hL := (tilt_meas s.coordinate).ennreal_ofReal
  have finite : ∀ᵐ ω ∂P, ENNReal.ofReal (tilt X ω) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have pos (ω : Ω) : 0 ≤ tilt X ω := (exp_pos _).le
  have hi : Integrable (V ∘ T) P := by
    apply (integrable_map_measure mv.aestronglyMeasurable s.map.aemeasurable).mp
    have law := s.density
    unfold densityLaw at law
    rw [law,integrable_withDensity_iff_integrable_smul' hL finite]
    simpa only [ENNReal.toReal_ofReal (pos _),smul_eq_mul] using iw
  refine ⟨hi,ae_eq_condExp_of_forall_setIntegral_eq hm iw
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable⟩
  intro A hA _
  have ha := hm _ hA
  have eq : A.indicator (V ∘ T) =ᵐ[P] (A.indicator V) ∘ T := by
    filter_upwards [s.past A hA] with ω he
    change (T ω ∈ A ↔ ω ∈ A) at he
    by_cases h : ω ∈ A
    · simp [h,he.mpr h]
    · simp [h,mt he.mp h]
  rw [setIntegral_condExp hm hi hA,← integral_indicator ha,integral_congr_ae eq]
  change (∫ ω, A.indicator V (T ω) ∂P) = _
  rw [← integral_map s.map.aemeasurable (mv.indicator ha).aestronglyMeasurable,
    law,integral_withDensity_eq_integral_toReal_smul hL finite,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : ω ∈ A <;> simp [h,ENNReal.toReal_ofReal (pos ω)]

#print axioms quasi
#print axioms tilt_moment
#print axioms pull
end DS5.Gauss
