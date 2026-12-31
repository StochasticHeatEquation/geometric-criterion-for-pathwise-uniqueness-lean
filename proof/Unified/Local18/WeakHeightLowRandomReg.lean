import Unified.Local18.WeakHeightLowUnit
import Unified.Local17.WeakWitness

/-! Recover regularity at each positive deterministic time under an
arbitrary initial law using the actual conditional state projection.
No moments of the random initial measure are assumed. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ

def InitialStateProjection {Ω : Type*} {A : MeasurableSpace Ω} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Paths.Process Ω) (ξ : Ω → FM) (K : Law) : Prop :=
  ∀ t : ℝ≥0, ∀ f : FM → ℝ, Measurable f → Integrable (fun w => f (X t w)) P →
    P[fun w => f (X t w) | A] =ᵐ[P] fun w => ∫ ν, f ν ∂K t (ξ w)

universe v
theorem full_kernel_regular {K : Law} {α γ : ℝ}
    (actual : actualLaw.{v} K α γ) (ν : FM) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ η ∂K t ν, η ∈ Shift.regularMeasures := by
  obtain ⟨Ω,m,p,F,X,u,prob,path,law,_⟩ := (actual_states actual).1 ν
  letI : IsProbabilityMeasure p := prob
  obtain ⟨f,_,hf⟩ := path.fixed t ht
  rw [← law t]
  exact (ae_map_iff path.adapted.measurable.aemeasurable Shift.measurable_regularMeasures).mpr
    (hf.mono fun w hw => ⟨f w,hw⟩)

variable {Ω : Type*} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {K : Law} {α γ : ℝ} {X : Paths.Process Ω} {ξ : Ω → FM}

theorem random_state_regular (actual : actualLaw.{v} K α γ) (hA : A ≤ F 0)
    (ad : Adapted F X) (proj : InitialStateProjection (A := A) P X ξ K)
    (t : ℝ≥0) (ht : 0 < t) : ∀ᵐ w ∂P, X t w ∈ Shift.regularMeasures := by
  let f : FM → ℝ := Shift.regularMeasuresᶜ.indicator (fun _ => 1)
  have mf : Measurable f := measurable_const.indicator Shift.measurable_regularMeasures.compl
  have pf (ν : FM) : 0 ≤ f ν := by
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have bf (ν : FM) : f ν ≤ 1 := by
    by_cases h : ν ∈ Shift.regularMeasuresᶜ <;> simp [f,h]
  have i : Integrable (fun w => f (X t w)) P :=
    (integrable_const (1:ℝ)).mono' (mf.comp ad.measurable).aestronglyMeasurable
      (ae_of_all _ fun w => (Real.norm_of_nonneg (pf _)).trans_le (bf _))
  have p := proj t f mf i
  have z (w : Ω) : (∫ ν, f ν ∂K t (ξ w)) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [full_kernel_regular actual (ξ w) ht] with ν hw
    exact indicator_of_notMem (show ν ∉ Shift.regularMeasuresᶜ from fun hn => hn hw) _
  have e : (∫ w, f (X t w) ∂P) = 0 := by
    rw [← integral_condExp (hA.trans (F.le 0))]
    calc
      _ = ∫ w, (0:ℝ) ∂P := integral_congr_ae (p.mono fun w hw => hw.trans (z w))
      _ = 0 := by simp
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun w => pf _) i).mp e
  filter_upwards [hzero] with w hw
  by_contra h
  have eq : f (X t w) = 1 := indicator_of_mem h _
  exact one_ne_zero (eq.symm.trans hw)

end Unified.Local18
#print axioms Unified.Local18.full_kernel_regular
#print axioms Unified.Local18.random_state_regular
