import Unified.L15Boundary.PhysicalDimension

/- Scope checks and a general spectral specialization for the boundary mass.
   No chosen dyadic contraction point, fixed Hölder exponent, equality
   of eigenfunctions, extension or extra drift estimate is required here. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open Unified.Theory14 Unified.DotTakeover
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
set_option maxHeartbeats 2400000

/-- Apply to any witness, including the one supplied by strict_fixed.
    Only the law and the exponent are identified. -/
theorem paper_kernel_rho (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    K = (selectSpectrum ha hg).kernel ∧ ρ = rhoOf ha hg := by
  have data : BoundaryConclusions.{0} K α γ ρ Φ :=
    physical_boundary_conclusions ha hg w
  exact ⟨unique_kernel w.1 (selectSpectrum ha hg).witness.1,
    (exact_return_iff ha hg).mp data.returns⟩

/-- The spectral witness may carry any additional information about its
    own eigenfunction. Retain it on the very same witness. -/
theorem paper_conclusions_same_witness
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    K = (selectSpectrum ha hg).kernel ∧
    ρ = rhoOf ha hg ∧ dimensionOf ha hg = 1-2*ρ ∧
    BoundaryConclusions.{v} K α γ ρ Φ ∧
    (dimensionOf ha hg ≤ (3-α)/(α*(1-γ)) - 1 ↔ 1 ≤ scaling α γ + ρ) ∧
    (dimensionOf ha hg = (3-α)/(α*(1-γ)) - 1 ↔ scaling α γ + ρ = 1) ∧
    ((3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg ↔ scaling α γ + ρ < 1) := by
  have data : BoundaryConclusions.{v} K α γ ρ Φ :=
    physical_boundary_conclusions ha hg w
  obtain ⟨same,eq⟩ := paper_kernel_rho ha hg w
  exact ⟨same,eq,by rw [eq,dimensionOf],data,threshold_at_any_return ha hg data.returns⟩

/-- Boundary mass for every actual law, every normalized spectral function
    and arbitrary positive Hölder exponent. Only the clauses used by the
    argument are requested. The normalization is the supremum on μ ≠ 0. -/
theorem mass_from_paper_clauses
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (law : Local17.Physical.actualLaw.{0} K α γ)
    (hr : 0 < ρ ∧ ρ < 1/2)
    (mf : Measurable Φ) (hz : Φ 0 = 0) (nn : ∀ ν, 0 ≤ Φ ν)
    (norm : (⨆ x : Local17.Physical.State, Φ x.val / wide 128 x.val) = 1)
    (boxes : positiveBoxes Φ)
    {D θ : ℝ} (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν) :
    MassConclusion.{v} α γ ρ Φ := by
  have unit : Local17.HasWeightedNorm Local17.Physical.V (fun x => Φ x.val) 1 := by
    have e : (fun x : Local17.Physical.State => |Φ x.val| / Local17.Physical.V x) =
        (fun x => Φ x.val / wide 128 x.val) := by
      funext x
      rw [abs_of_nonneg (nn _),Local17.Physical.weight_formula]
      rfl
    unfold Local17.HasWeightedNorm
    rw [e]
    letI : Nonempty Local17.Physical.State := ⟨Group12.Ratio.atom⟩
    let r : Local17.Physical.State → ℝ := fun x => Φ x.val / wide 128 x.val
    have h : (⨆ x, r x) = 1 := norm
    have hb : BddAbove (range r) := by
      by_contra bad
      have h0 : (⨆ x, r x) = 0 := (csSup_of_not_bddAbove bad).trans Real.sSup_empty
      linarith
    have hu := isLUB_ciSup hb
    rw [h] at hu
    exact hu
  have dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν :=
    BoxTail.norm_bound_from_spectral hz nn unit
  have law' : Local17.Physical.actualLaw.{v} K α γ := by
    obtain ⟨J,hJ⟩ := law_of_range.{v} ha.1 ha.2 hg.1 hg.2
    obtain ⟨L,hL,uniq,_⟩ := SHEUnified.ZoomHits.zoom_boundary_hits_power.{v} ha hg
    have hk : J = K := (uniq J hJ).trans (unique_kernel hL law)
    exact hk ▸ hJ
  intro S m P ip F rc fc μ X u hm hsol T ht
  have sol := power_kernel law' hsol
  have base : Theory15.BoundaryPower P F μ X u K α γ := sol
  obtain ⟨B,mb,_,_,full⟩ := MPDyadic.from_spectral base hr mf hz nn unit
    (fun b hb => eigen b hb.1 hb.2) ht
  have support := Theory15.boundary_support_identification_actual (B := B) base ht
    hr.1 hr.2 mf dom boxes hθ reg wider eigen full
  have two : twoCentreInput P Φ X (scaling α γ) ρ T :=
    SHEUnified.K4.two_center_moment sol ht hr.1 hr.2 mf hz dom hθ reg wider eigen
  have path := (sol.data hm ht).1.1
  have en := energy_of_vague path ht hr.1 hr.2 mf dom two (B := B) full
  refine ⟨B,mb,full,?_⟩
  filter_upwards [en,support] with ω he hs
  refine ⟨he,hs.1,?_⟩
  intro z hz' eq
  simpa only [NNReal.coe_eq_zero] using hs.2 z hz' eq

end SHEUnified.BoundaryFive
