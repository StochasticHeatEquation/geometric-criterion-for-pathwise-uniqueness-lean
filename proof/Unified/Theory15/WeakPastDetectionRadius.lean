import Unified.Theory15.WeakPastDetectionCover
import Unified.Theory15.WeakPastDetectionOrbit
import Unified.Theory15.WeakPastDetectionGiven

/-! The radius, every scale eigenrelation and the Holder bound are
obtained for a single normalized witness. The endpoint exponent is
allowed throughout this file. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15
universe v
variable {K : Law} {α γ T b : ℝ}

set_option maxHeartbeats 2200000 in
theorem boundary_actual_regular_spectrum (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      (∃ D, 0 ≤ D ∧ spectralHolder G D (1/8)) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  obtain ⟨rad,range,hρ,eq,F,lim,pos⟩ := boundary_discrete_spectrum actual hb surv sm
  refine ⟨rad,range,hρ,eq,?_⟩
  let k := powerIndex α γ
  let ρ := Real.log (radius (transition K k b)) / Real.log b
  have lim' : discreteLimit K k b (b ^ ρ) (1/8) F := by
    have e : b ^ ρ = radius (transition K k b) := eq
    rw [e]
    exact lim
  exact actual_boundary_average actual ⟨hb.1,by linarith [hb.2]⟩ hρ.1.le lim' pos

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

set_option maxHeartbeats 2600000 in
/-- Arbitrary finite deterministic start, either noise type. The sequence
starts at T. Every other supplied limit has this law and is measurable
in the past of the same filtered space. -/
theorem actual_dyadic_limit
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧ Φ 0 = 0 ∧
      (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
      (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
      (∃ D, 0 ≤ D ∧ spectralHolder Φ D (1/8)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
      ∃ B : Ω → Measure ℝ, Measurable[beforeTerminal F T] B ∧ Measurable B ∧
        IsProbabilityMeasure (P.map B) ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
        (∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
        ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
          CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
            (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
          B =ᵐ[P] B' ∧ P.map B = P.map B' ∧ Measurable[beforeTerminal F T] B' := by
  obtain ⟨_,_,hρ,eq,Φ,mf,bf,z,dom,p,norm,low,holder,eig⟩ :=
    boundary_actual_regular_spectrum (weak_dyadic_data sol ht).1 hb surv sm
  obtain ⟨B,mb,_,fin,both⟩ := dyadic_boundary_measure_limit_half sol ht mf dom
    (eig (1/2) ⟨by norm_num,by norm_num⟩)
  have lim := both.mono (fun w h => And.intro (fin w) h.1)
  obtain ⟨pre,_,pr,uniq⟩ := given_dyadic_limit_past sol ht mf dom lim
  refine ⟨hρ,eq,Φ,mf,bf,z,dom,p,norm,low,holder,eig,B,pre,mb,pr,fin,
    both.mono (fun _ h => h.1),?_⟩
  intro B' lim'
  have same := uniq B' lim'
  exact ⟨same.1,same.2,(given_dyadic_limit_past sol ht mf dom lim').1⟩

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_actual_regular_spectrum
#print axioms Unified.Local17.Physical.boundary_actual_regular_spectrum
#check @Unified.Local17.Physical.actual_dyadic_limit
#print axioms Unified.Local17.Physical.actual_dyadic_limit
