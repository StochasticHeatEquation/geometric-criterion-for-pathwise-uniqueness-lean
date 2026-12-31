import Unified.Theory15.WeakPastDetectionSpectral
import Unified.Local17.Drop32

/-! Use the actual heat law and its order-26 tail. For a dyadic ratio
with local survival the off-box drift is a consequence. The all-ratio
eigenfunction and the discrete eigenfunction are kept distinct. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local17.Physical
universe v
variable {K : Law} {α γ b : ℝ}

set_option maxHeartbeats 1400000 in
theorem boundary_drift_of_local_survival (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b) :
    ∃ L : ℝ, 0 < L ∧ ∀ ν ∉ lateBox L, readQ K focus (powerIndex α γ) b wide ν ≤
      b * Real.sqrt b * wide ν := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have sm : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have scale := actual_scaling actual
  have one : unitMean K := fun μ => (unit μ).2.2
  have ini : ∀ μ, K 0 μ = Measure.dirac μ := fun μ => (unit μ).1
  have law := heat_of_unit scale one ini b ⟨bi.1,bi.2.le⟩
  have gate := gate_of_local scale one ini sm surv
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  obtain ⟨R,hr,big⟩ := large_drift bi law (critical_scale hb (power_half actual)) (tail b bi)
  obtain ⟨M,hm,small⟩ := bounded_drift sm law gate hr
    (mul_pos hb.1 (Real.sqrt_pos.mpr hb.1))
  refine ⟨M,hm,?_⟩
  intro ν hn
  by_cases hi : R < moment ν 1
  · have e : rawWeight (1/4) 8 = wide :=
      (raw_restore (by norm_num : (0:ℝ)<1/4) 8).symm.trans restore_V
    rw [← e]
    exact big ν hi (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨le_rfl,by norm_num⟩
  by_cases hz : ν = 0
  · rw [hz,← restore_V, readQ, restoreZero_zero, mul_zero]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [zero_ae hb.1 (law 0)] with ξ hξ
    simp [hξ]
  let x : State := ⟨ν,hz⟩
  have out : x ∉ box Y Z M := fun h => hn ⟨h.1,h.2⟩
  change readQ K focus (powerIndex α γ) b wide x.val ≤ b * Real.sqrt b * wide x.val
  rw [← restore_V,read_act (f:=V) (measurable_weight my mz (1/4) 8),restoreZero_val]
  exact small x out (le_of_not_gt hi) (1/4) ⟨by norm_num,by norm_num⟩ 8 (by norm_num)

end Unified.Local17.Physical

namespace Unified.Local17.Physical
open Unified.Theory15
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ T b ρ D θ : ℝ} {Φ : FM → ℝ} {B : Ω → Measure ℝ}

set_option maxHeartbeats 1800000 in
/-- No off-box drift or chosen box is needed given local survival at a
small dyadic ratio. The given limit may be an arbitrary a.s. version. -/
theorem boundary_support_from_survival (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (dy : ∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d)
    (surv : localSurvival K (powerIndex α γ) b)
    (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, CriticalGeometry.unitWeight K (powerIndex α γ) ρ d p c)
    (eigen : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν,
      readQ K focus (powerIndex α γ) s Φ ν = s ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (CriticalGeometry.boundaryDensity Φ X (powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  obtain ⟨L,hl,off⟩ := boundary_drift_of_local_survival (weak_dyadic_data sol ht).1 hb surv
  refine boundary_support_identification sol ht hp hr mf dom low hθ reg wider
    (fun s hs us => eigen s ⟨hs,us⟩) hl hb.1 (by linarith [hb.2]) dy ?_ lim
  exact fun ν hn => off ν fun h => hn ⟨h.2,h.1⟩

set_option maxHeartbeats 2600000 in
/-- A genuine all-ratio eigenfunction and its dyadic measure from the
original analytic inputs to actual_spectral. The support implication
requires regularity for THIS eigenfunction. -/
theorem dyadic_limit_via_actual_spectrum
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8))
    (access : zoomAccess K (powerIndex α γ) b)
    {C E : ℝ} (hc : 0 < C) (he : 0 < E)
    {Ω' : Type*} [MeasurableSpace Ω'] {p : Measure Ω'} [IsProbabilityMeasure p]
    {H : Set Ω'} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω'} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ C * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ C * readQ K focus (powerIndex α γ) (b^n) wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ E) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
      ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧
        Φ 0 = 0 ∧ (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
        (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
        (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
        ∃ B : Ω → Measure ℝ, Measurable B ∧
          (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
            CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
              (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
          ((∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) → ρ < 1/2 →
            (∃ D θ : ℝ, 0 < θ ∧ spectralHolder Φ D θ) →
            (∀ d : ℝ, 128 ≤ d → ∀ q : ℝ, 1/8 ≤ q → q ≤ 3/4 →
              ∃ c : ℝ, CriticalGeometry.unitWeight K k ρ d q c) →
            ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
              ∀ f : ℝ → ℝ≥0, Continuous f →
                (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
                (B w).support = frontier {z | f z = 0}) := by
  have actual := (weak_dyadic_data sol ht).1
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  obtain ⟨_,_,hρ,eq,_,Φ,mf,bf,z,dom,pos,norm,low,eigen⟩ :=
    actual_spectral actual (tail b bi) (actual_scaling actual) hb surv sm access
      hc he ph cover num events weights
  obtain ⟨B,mb,lim⟩ := dyadic_boundary_measure_limit sol ht mf dom
    (fun s hs us => eigen s ⟨hs,us⟩)
  refine ⟨hρ,eq,Φ,mf,bf,z,dom,pos,norm,low,eigen,B,mb,lim,?_⟩
  rintro dy hr ⟨D,θ,hθ,reg⟩ wider
  exact boundary_support_from_survival sol ht hb dy surv hρ.1 hr mf dom low hθ reg wider eigen lim

end Unified.Local17.Physical

end

#check @Unified.Local17.Physical.boundary_drift_of_local_survival
#print axioms Unified.Local17.Physical.boundary_drift_of_local_survival
#check @Unified.Local17.Physical.boundary_support_from_survival
#print axioms Unified.Local17.Physical.boundary_support_from_survival
#check @Unified.Local17.Physical.dyadic_limit_via_actual_spectrum
#print axioms Unified.Local17.Physical.dyadic_limit_via_actual_spectrum
