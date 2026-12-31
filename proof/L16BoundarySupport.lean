import L16BoundaryRead
import L16BoundaryTouch

/-! Support for the supplied vague limit, with its original indexing.
The inner and outer rational intervals run over a countable family.
The one event thus obtained works for all points and density versions. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ
open SHEClosed.Joint

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ}
    {Φ : FM → ℝ} {B : Ω → Measure ℝ} {ρ D θ β L : ℝ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 1800

theorem support_zero_on_miss
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w))
    (pre : completed_open_hits P F X T)
    {a l r b : ℝ} (al : a < l) (lr : l < r) (rb : r < b) :
    ∀ᵐ w ∂P, recoveredBoundary X T w ∩ Ioo a b = ∅ → B w (Ioo l r) = 0 := by
  have path := (weak_past_data sol ht).1
  obtain ⟨actual,mean,tr⟩ := support_actual_transition sol
  let k := scaling α γ
  have sc : zoomKernel K k := Local17.Physical.actual_scaling actual
  obtain ⟨V,hV,same⟩ := SHEUnified.K4.dyadic_boundary_version path ht mf dom lim
  have mb : Measurable V := hV.1.mono (iSup_le fun n => (dyadicInfo F ht).le n) le_rfl
  let d := boundarySequence Φ X k ρ T
  have vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (V w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (d n w))) ∧
      vagueOn (fun n => volume.withDensity (d n w)) (V w) := by
    filter_upwards [hV.2.2] with w v'
    exact ⟨hV.2.1 w,dyadicFinite dom ht X k ρ w,v'.2⟩
  obtain ⟨A,hw⟩ := SHEUnified.K4.spectral_five_weights wider
  obtain ⟨C,_,he⟩ := geometry_hit_estimates actual
  have law := support_actual_hit_law sol ht pre
  have steps := fromFiveWeights path.adapted path.initial mean tr sc hw T
  have miss := (fourToProfiles (powersToFour ht (stepsToPowers path steps))).2
  have tail := tailByHit path mf dom he law miss al lr rb
  filter_upwards [same,missFromTail vague mb tail] with w hv hm h
  rw [hv]
  exact hm h

theorem boundary_support_identification_original (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w))
    (pre : completed_open_hits P F X T) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  let Γ := recoveredBoundary X T
  have each (a b c e : ℚ) : ∀ᵐ w ∂P, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < e →
      ((Γ w ∩ Icc (b:ℝ) c).Nonempty → 0 < B w (Ioo (a:ℝ) e)) ∧
      (Γ w ∩ Ioo (a:ℝ) e = ∅ → B w (Ioo (b:ℝ) c) = 0) := by
    by_cases h : (a:ℝ) < b ∧ (b:ℝ) < c ∧ (c:ℝ) < e
    · have pos := support_positive_on_hit sol ht hp hr mf dom low hθ reg wider eigen lim
        h.1 h.2.1.le h.2.2
      have miss := support_zero_on_miss sol ht mf dom wider lim pre h.1 h.2.1 h.2.2
      filter_upwards [pos,miss] with w p q _ _ _
      exact ⟨p,q⟩
    exact ae_of_all _ fun _ ab bc ce => (h ⟨ab,bc,ce⟩).elim
  filter_upwards [weak_fixed_density sol ht, ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun e => each a b c e] with w hx both
  have supp : (B w).support = Γ w := nestedSupport (B w) isClosed_frontier both
  refine ⟨supp,?_⟩
  intro f cf hf
  have uniq := Paths.density_unique (Shift.recoveredProfile (X T.toNNReal w)).continuous
    cf (hx.symm.trans hf)
  rw [supp]
  unfold Γ recoveredBoundary
  simp only [uniq,NNReal.coe_eq_zero]

theorem boundary_support_identification_actual (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} :=
  boundary_support_identification_original sol ht hp hr mf dom low hθ reg wider eigen lim
    (completed_open_hits_actual sol ht)

end Unified.Theory15
end

#check @Unified.Theory15.support_zero_on_miss
#print axioms Unified.Theory15.support_zero_on_miss
#check @Unified.Theory15.boundary_support_identification_original
#print axioms Unified.Theory15.boundary_support_identification_original
#check @Unified.Theory15.boundary_support_identification_actual
#print axioms Unified.Theory15.boundary_support_identification_actual
