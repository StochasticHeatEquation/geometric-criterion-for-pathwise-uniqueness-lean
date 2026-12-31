import Unified.Theory15.WeakPastDetectionDyadic
import Unified.Theory15.WeakPastDetectionHits
import SHEUnified.K4.BoundaryLocalTest

/-! Support of an arbitrary dyadic limit. This adapts the nested-interval
argument of batch04 G19BoundaryMass and separates it from the energy estimate.
The zero start is retained. A measurable version is constructed and removed
by almost sure equality. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ}
    {Φ : FM → ℝ} {B : Ω → Measure ℝ} {ρ D θ β L : ℝ}

open SHEClosed.Joint

set_option maxHeartbeats 2400000 in
theorem support_from_dyadic_version (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (drift : ∀ ν, ¬ hitBox L ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β * Real.sqrt β) * wide 128 ν)
    (lim : boundaryLimit P F Φ X (scaling α γ) ρ ht B) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  obtain ⟨actual,path,_,mean,tr,left⟩ := weak_dyadic_data sol ht
  let k := scaling α γ
  have sc : zoomKernel K k := Local17.Physical.actual_scaling actual
  have ev := eigen (1/2) (by norm_num) (by norm_num)
  have mb : Measurable B := lim.1.mono (iSup_le fun n => (dyadicInfo F ht).le n) le_rfl
  let d := boundarySequence Φ X k ρ T
  have vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (d n w))) ∧
      vagueOn (fun n => volume.withDensity (d n w)) (B w) := by
    filter_upwards [lim.2.2] with w v'
    exact ⟨lim.2.1 w, dyadicFinite dom ht X k ρ w, v'.2⟩
  obtain ⟨A, hw⟩ := SHEUnified.K4.spectral_five_weights wider
  obtain ⟨C, hc, he⟩ := geometry_hit_estimates actual
  have est : Theory15.BoundaryEstimates K k ρ A C β L :=
    ⟨⟨hp,hr⟩, ⟨hw.1,hc.le⟩, ⟨hb,sb⟩, dy, hl, he.2.1, hw.2.1, drift⟩
  obtain ⟨f, _, hf⟩ := path.fixed T.toNNReal (Real.toNNReal_pos.mpr ht)
  have eq : ∀ᵐ w ∂P, (X T.toNNReal w : Measure ℝ) =
      Paths.densityMeasure (Shift.recoveredProfile (X T.toNNReal w)) :=
    hf.mono fun w h => Shift.recover_spec ⟨f w, h.1, h.2⟩
  let Γ := Theory15.recoveredBoundary X T
  have law : hitLaw P F (unitHit K) X k ht Γ :=
    hitFromState path.adapted ht left tr sc (fun w =>
      (Shift.recoveredProfile (X T.toNNReal w)).continuous) eq
  have steps := fromFiveWeights path.adapted path.initial mean tr sc hw T
  have miss := (fourToProfiles (powersToFour ht (stepsToPowers path steps))).2
  have each (a b c e : ℚ) : ∀ᵐ w ∂P, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < e →
      ((Γ w ∩ Icc (b:ℝ) c).Nonempty → 0 < B w (Ioo (a:ℝ) e)) ∧
      (Γ w ∩ Ioo (a:ℝ) e = ∅ → B w (Ioo (b:ℝ) c) = 0) := by
    by_cases h : (a:ℝ) < b ∧ (b:ℝ) < c ∧ (c:ℝ) < e
    · have pos : ∀ᵐ w ∂P, (Γ w ∩ Icc (b:ℝ) c).Nonempty → 0 < B w (Ioo (a:ℝ) e) := by
        by_cases hμ : μ = 0
        · have hz := (weak_boundary_zoomBounds sol ht est b c).2 hμ
          filter_upwards [hz] with w hw'
          simp [Γ,hw']
        exact Theory02.weak_local_mass_on_hit sol hμ ht hp hr mf dom low hθ reg hw
          ev lim est h.1 h.2.1.le h.2.2
      have tail := tailByHit path mf dom he law miss h.1 h.2.1 h.2.2
      filter_upwards [pos, missFromTail vague mb tail] with w p q _ _ _
      exact ⟨p,q⟩
    exact ae_of_all _ fun _ ab bc ce => (h ⟨ab,bc,ce⟩).elim
  filter_upwards [eq, ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun e => each a b c e] with w hx both
  have supp : (B w).support = Γ w := nestedSupport (B w) isClosed_frontier both
  refine ⟨supp, ?_⟩
  intro g cg hg
  have uniq := Paths.density_unique (Shift.recoveredProfile (X T.toNNReal w)).continuous
    cg (hx.symm.trans hg)
  rw [supp]
  unfold Γ Theory15.recoveredBoundary
  simp only [uniq, NNReal.coe_eq_zero]


/-- The supplied limit itself has the desired support. The preterminal hit
property is proved by hitFromState for the actual continuous read, with no
preterminal measurability assumption on B. -/
theorem boundary_support_identification (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (drift : ∀ ν, ¬ hitBox L ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β * Real.sqrt β) * wide 128 ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  have path := (weak_dyadic_data sol ht).2.1
  obtain ⟨V,hV,same⟩ := SHEUnified.K4.dyadic_boundary_version path ht mf dom lim
  have h := support_from_dyadic_version sol ht hp hr mf dom low hθ reg wider eigen
    hl hb sb dy drift hV
  filter_upwards [same,h] with w hw hv
  rw [hw]
  exact hv

/-- A single random measure witnessing convergence and support. -/
theorem dyadic_limit_with_support (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (drift : ∀ ν, ¬ hitBox L ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β * Real.sqrt β) * wide 128 ν) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧
      ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) ∧
        (B w).support = recoveredBoundary X T w ∧
        ∀ f : ℝ → ℝ≥0, Continuous f →
          (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
          (B w).support = frontier {x | f x = 0} := by
  obtain ⟨B,mb,lim⟩ := dyadic_boundary_measure_limit sol ht mf dom eigen
  have supp := boundary_support_identification sol ht hp hr mf dom low hθ reg wider eigen
    hl hb sb dy drift lim
  refine ⟨B,mb,?_⟩
  filter_upwards [lim,supp] with w h s
  exact ⟨h.1,h.2,s⟩

end Unified.Theory15
end

#check @Unified.Theory15.support_from_dyadic_version
#print axioms Unified.Theory15.support_from_dyadic_version
#check @Unified.Theory15.boundary_support_identification
#print axioms Unified.Theory15.boundary_support_identification
#check @Unified.Theory15.dyadic_limit_with_support
#print axioms Unified.Theory15.dyadic_limit_with_support
