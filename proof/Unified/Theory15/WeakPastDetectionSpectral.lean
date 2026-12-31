import Unified.Theory15.WeakPastDetectionSupport

/-! Transfer the paper's normalization, positive infima, wider weights,
physical conditional kernel and drift exponent to the geometry declarations.
No extra nonempty-box assumption is used. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ


open SHEClosed.Joint
variable {Φ : FM → ℝ} {K : ℝ≥0 → Kernel FM FM} {k ρ : ℝ}

theorem normalized_boundary_dom (nn : ∀ ν, 0 ≤ Φ ν) (hz : Φ 0 = 0)
    (norm : (⨆ ν : Local17.Physical.State, Φ ν.val / wide 128 ν.val) = 1) :
    ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν := by
  let f := fun ν : Local17.Physical.State => Φ ν.val / wide 128 ν.val
  have bd : BddAbove (range f) := by
    by_contra bad
    exact one_ne_zero (norm.symm.trans (Real.iSup_of_not_bddAbove bad))
  intro ν
  refine ⟨nn ν,?_⟩
  by_cases hn : ν = 0
  · rw [hn,hz]
    exact wideNonneg _ _
  have hp : 0 < heatMoment ν 128 :=
    Local17.Physical.moment_pos ⟨ν,hn⟩ (by norm_num : (0:ℝ) < 128)
  have pos : 0 < wide 128 ν := by
    change 0 < heatMoment ν 128 ^ (1/4:ℝ) * (1+heatMoment ν 1)^(-8:ℝ)
    have h1 := heatMomentNonneg ν 1
    positivity
  have ratio : Φ ν / wide 128 ν ≤ 1 :=
    (le_ciSup bd (⟨ν,hn⟩ : Local17.Physical.State)).trans_eq norm
  simpa only [one_mul] using (div_le_iff₀ pos).mp ratio

theorem positive_boxes_of_nonempty_inf (nn : ∀ ν, 0 ≤ Φ ν)
    (inf : ∀ L : ℝ, 0 < L → (Local17.Physical.lateBox L).Nonempty →
      0 < sInf (Φ '' Local17.Physical.lateBox L)) :
    positiveBoxes Φ := by
  intro L hl
  by_cases ne : (Local17.Physical.lateBox L).Nonempty
  · have bd : BddBelow (Φ '' Local17.Physical.lateBox L) := by
      refine ⟨0,?_⟩
      rintro _ ⟨ν,_,rfl⟩
      exact nn ν
    exact ⟨_,inf L hl ne,fun ν h => csInf_le bd ⟨ν,⟨h.2,h.1⟩,rfl⟩⟩
  exact ⟨1,one_pos,fun ν h => (ne ⟨ν,h.2,h.1⟩).elim⟩

theorem boundary_unit_weights_of_range
    (wider : ∀ D : ℝ, 128 ≤ D → ∃ C : ℝ,
      ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 → ∀ q : ℝ, 6 ≤ q → q ≤ 8 →
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
        let W := fun η : FM => heatMoment η D ^ p * (1+heatMoment η 1)^(-q)
        Local17.readQ K Local17.Physical.focus k s W ν ≤
          C * s^ρ * (wide 128 ν + W ν)) :
    ∀ D : ℝ, 128 ≤ D → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ C : ℝ, unitWeight K k ρ D p C := by
  intro D hd p hp up
  obtain ⟨C,hC⟩ := wider D hd
  exact ⟨C,fun s hs us ν => hC p hp up 8 (by norm_num) le_rfl s ⟨hs,us⟩ ν⟩

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α γ T D θ : ℝ} {B : Ω → Measure ℝ}

theorem dyadic_limit_of_spectral_normalization
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : @Measurable FM ℝ (borel FM) inferInstance Φ)
    (nn : ∀ ν, 0 ≤ Φ ν) (hz : Φ 0 = 0)
    (norm : (⨆ ν : Local17.Physical.State, Φ ν.val / wide 128 ν.val) = 1)
    (eigen : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, Local17.readQ K Local17.Physical.focus
      (Local17.Physical.powerIndex α γ) s Φ ν = s ^ ρ * Φ ν) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧
      ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) := by
  rw [← Local17.Physical.giry_eq_weak] at mf
  exact dyadic_boundary_measure_limit sol ht mf (normalized_boundary_dom nn hz norm)
    (fun s hs us => eigen s ⟨hs,us⟩)

set_option maxHeartbeats 1600000 in
theorem boundary_support_of_spectral_normalization
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : @Measurable FM ℝ (borel FM) inferInstance Φ)
    (nn : ∀ ν, 0 ≤ Φ ν) (hz : Φ 0 = 0)
    (norm : (⨆ ν : Local17.Physical.State, Φ ν.val / wide 128 ν.val) = 1)
    (eigen : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, Local17.readQ K Local17.Physical.focus
      (Local17.Physical.powerIndex α γ) s Φ ν = s ^ ρ * Φ ν)
    (hp : 0 < ρ) (hr : ρ < 1/2)
    (inf : ∀ L : ℝ, 0 < L → (Local17.Physical.lateBox L).Nonempty →
      0 < sInf (Φ '' Local17.Physical.lateBox L))
    (hθ : 0 < θ) (reg : Local17.Physical.spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (drift : ∃ L : ℝ, 0 < L ∧ ∃ d : ℕ, 1 ≤ d ∧
      ∀ ν ∉ Local17.Physical.lateBox L,
        Local17.readQ K Local17.Physical.focus (Local17.Physical.powerIndex α γ)
          ((1/2:ℝ)^d) Local17.Physical.wide ν ≤
          ((1/2:ℝ)^d) ^ (3/2:ℝ) * Local17.Physical.wide ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  rw [← Local17.Physical.giry_eq_weak] at mf
  obtain ⟨L,hl,d,hd,off⟩ := drift
  let b := (1/2:ℝ)^d
  have hb : 0 < b := by unfold b; positivity
  have sb : b < 1 := lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hd) (by norm_num)
  have rate : b ^ (3/2:ℝ) = b * Real.sqrt b := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hb,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine boundary_support_identification sol ht hp hr mf (normalized_boundary_dom nn hz norm)
    (positive_boxes_of_nonempty_inf nn inf) hθ reg wider (fun s hs us => eigen s ⟨hs,us⟩)
    hl hb sb ⟨d,hd,rfl⟩ ?_ lim
  intro ν hν
  rw [← rate]
  exact off ν (fun h => hν ⟨h.2,h.1⟩)

end Unified.Theory15
end

#check @Unified.Theory15.normalized_boundary_dom
#print axioms Unified.Theory15.normalized_boundary_dom
#check @Unified.Theory15.positive_boxes_of_nonempty_inf
#print axioms Unified.Theory15.positive_boxes_of_nonempty_inf
#check @Unified.Theory15.boundary_unit_weights_of_range
#print axioms Unified.Theory15.boundary_unit_weights_of_range
#check @Unified.Theory15.dyadic_limit_of_spectral_normalization
#print axioms Unified.Theory15.dyadic_limit_of_spectral_normalization
#check @Unified.Theory15.boundary_support_of_spectral_normalization
#print axioms Unified.Theory15.boundary_support_of_spectral_normalization
