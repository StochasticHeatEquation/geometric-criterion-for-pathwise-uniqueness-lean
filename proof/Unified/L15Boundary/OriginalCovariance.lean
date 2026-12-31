import Unified.L15Boundary.Covariance
import Unified.L15Boundary.Dimension
import Unified.Local17.PhysicalBridge
import JointTransport.Martingale

/-! Literal original boundary-covariance output, under the same spectrum
and actual transition, without proving or strengthening the spectrum. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
namespace OriginalCovariance
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
local notation "PFocus" => Unified.Local17.Physical.focus
local notation "PMoment" => Unified.Local17.Physical.moment
local notation "PScale" => Unified.Local17.Physical.powerIndex

theorem focus_same (h k x : ℝ) (ν : FM) :
    PFocus h k x ν = CriticalGeometry.focus h k x ν := rfl

theorem weight_same (ν : FM) :
    Unified.Local17.Physical.wide ν = CriticalGeometry.wide 128 ν := rfl

theorem holder_same (Φ : FM → ℝ) (D θ : ℝ) :
    Unified.Local17.Physical.spectralHolder Φ D θ ↔
      CriticalGeometry.spectralHolder Φ D θ := Iff.rfl

theorem powerIndex_same (α γ : ℝ) : PScale α γ = scaling α γ := rfl

theorem readQ_same (K : Law) (k b : ℝ) (Φ : FM → ℝ) (μ : FM) :
    Unified.Local17.readQ K PFocus k b Φ μ = CriticalGeometry.unitQ K k b Φ μ := rfl

/-- The exact Borel set definition from the original lemma, including
the inverse-coordinate map and scaling of the finite nonnegative measure. -/
theorem focus_borel (h k x : ℝ) (hh : 0 < h) (ν : FM)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (PFocus h k x ν).toMeasure A =
      ENNReal.ofReal (h^(-k-1/2)) * ν.toMeasure ((fun z => x+Real.sqrt h*z) '' A) := by
  let R := Real.sqrt h
  have hR : R ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  change ((ENNReal.ofReal (h^(-k-1/2)) •
    ν.toMeasure.map (fun z => (z-x)/R)) : Measure ℝ) A = _
  rw [smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hA]
  have e : (fun z : ℝ => (z-x)/R) ⁻¹' A = (fun z : ℝ => x+Real.sqrt h*z) '' A := by
    ext z
    constructor
    · intro hz
      refine ⟨(z-x)/R,hz,?_⟩
      change x+R*((z-x)/R) = z
      field_simp <;> ring
    · rintro ⟨y,hy,rfl⟩
      change (x+R*y-x)/R ∈ A
      have ey : (x+R*y-x)/R = y := by field_simp <;> ring
      rw [ey]
      exact hy
  rw [e]

/-- The stated U=Y256^(1/4)(1+Z)^(-8)+Y256^(3/4)(1+Z)^(-8),
not a larger weight or an independently chosen observable. -/
def paperU (ν : FM) : ℝ :=
  (PMoment ν 256)^(1/4:ℝ)*(1+PMoment ν 1)^(-8:ℝ) +
  (PMoment ν 256)^(3/4:ℝ)*(1+PMoment ν 1)^(-8:ℝ)

theorem paperU_same (ν : FM) : paperU ν = CriticalGeometry.decorWeight ν := rfl

theorem ratio_iff {s r : ℝ} (hs : 0 < s) :
    r/s ∈ Icc (1/2:ℝ) 1 ↔ r ∈ Icc (s/2) s := by
  constructor
  · intro h
    have a := (le_div_iff₀ hs).mp h.1
    have b := (div_le_iff₀ hs).mp h.2
    exact ⟨by linarith,by simpa using b⟩
  · intro h
    exact ⟨(le_div_iff₀ hs).mpr (by linarith [h.1]),
      (div_le_iff₀ hs).mpr (by simpa using h.2)⟩

/-- Literal conditional-restart covariance, with a single choice of
positive constants before every finite restart, solution law and scale. -/
def ConditionalStatement (α γ : ℝ) (Φ : FM → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}, Power P F α γ μ X u →
      ∀ T s r x y : ℝ, 0 < s → s ≤ T → r/s ∈ Icc (1/2:ℝ) 1 → x ≠ y →
      let k := PScale α γ
      let zoomed := fun h i (ω : Ω) => PFocus h k i (X (T-h).toNNReal ω)
      let f := fun ω => Φ (zoomed r x ω)
      let g := fun ω => Φ (zoomed r y ω)
      ∀ᵐ ω ∂P, |P[f*g | F (T-s).toNNReal] ω -
        P[f | F (T-s).toNNReal] ω * P[g | F (T-s).toNNReal] ω| ≤
        C * Real.exp (-(c * (|x-y|^2/s))) * (paperU (zoomed s x ω) + paperU (zoomed s y ω))

/-- The same fixed restart statement at an arbitrary deterministic
finite state, including zero, with the exact spectral transition K. -/
def KernelStatement (K : Law) (α γ : ℝ) (Φ : FM → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (π : FM) (s r x y : ℝ),
    0 < s → r/s ∈ Icc (1/2:ℝ) 1 → x ≠ y →
    let k := PScale α γ
    let L := K (s-r).toNNReal π
    let f := fun ν => Φ (PFocus r k x ν)
    let g := fun ν => Φ (PFocus r k y ν)
    |(∫ ν, f ν*g ν ∂L) - (∫ ν, f ν ∂L)*(∫ ν, g ν ∂L)| ≤
      C * Real.exp (-(c * (|x-y|^2/s))) *
       (paperU (PFocus s k x π) + paperU (PFocus s k y π))

/-- Only the original spectral proposition's actual measurability,
V-normalized envelope and Holder fields are consumed. No new spectral
hypothesis or conditional restart law is introduced. -/
theorem conditional_of_spectral_fields {K : Law} {α γ : ℝ} {Φ : FM → ℝ}
    (law : Local17.Physical.actualLaw.{v} K α γ)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ Unified.Local17.Physical.wide ν)
    (hreg : ∃ D θ : ℝ, 0 < θ ∧ Unified.Local17.Physical.spectralHolder Φ D θ) :
    ConditionalStatement.{v} α γ Φ := by
  obtain ⟨D,θ,hθ,reg⟩ := hreg
  obtain ⟨C,c,hC,hc,H⟩ := boundary_covariance law mf
    (show ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ CriticalGeometry.wide 128 ν from dom)
    hθ ((holder_same Φ D θ).mp reg)
  refine ⟨C,c,hC,hc,?_⟩
  intro Ω m P ip F fr fc μ X u sol T s r x y hs st hr xy
  exact H sol T s r x y hs st ((ratio_iff hs).mp hr) xy

theorem kernel_of_spectral_fields {K : Law} {α γ : ℝ} {Φ : FM → ℝ}
    (law : Local17.Physical.actualLaw.{v} K α γ)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ Unified.Local17.Physical.wide ν)
    (hreg : ∃ D θ : ℝ, 0 < θ ∧ Unified.Local17.Physical.spectralHolder Φ D θ) :
    KernelStatement K α γ Φ := by
  obtain ⟨D,θ,hθ,reg⟩ := hreg
  obtain ⟨C,c,hC,hc,H⟩ := boundary_covariance_kernel law mf
    (show ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ CriticalGeometry.wide 128 ν from dom)
    hθ ((holder_same Φ D θ).mp reg)
  refine ⟨C,c,hC,hc,?_⟩
  intro π s r x y hs hr xy
  exact H π s r x y hs ((ratio_iff hs).mp hr) xy

/-- The existing R14 full, same-witness Spectrum interface, untouched.
The strict-spectral component remains an upstream obligation, not a new
condition on the original covariance theorem. -/
theorem original_boundary_covariance {K : Law} {α γ ρ : ℝ} {Φ : FM → ℝ}
    (law : Local17.Physical.actualLaw.{v} K α γ)
    (sp : Spectrum K (PScale α γ) ρ Φ) :
    ConditionalStatement.{v} α γ Φ ∧ KernelStatement K α γ Φ := by
  obtain ⟨D,θ,hθ,reg⟩ := sp.holder
  have hreg : ∃ D θ : ℝ, 0 < θ ∧ Unified.Local17.Physical.spectralHolder Φ D θ :=
    ⟨D,θ,hθ,(holder_same Φ D θ).mpr reg⟩
  exact ⟨conditional_of_spectral_fields law sp.meas sp.dom hreg,
    kernel_of_spectral_fields law sp.meas sp.dom hreg⟩

/-- Direct consumption by the currently shared actual spectral interface,
where its original Holder estimate is a separate output of the same
spectral theorem. The same Φ occurs throughout. -/
theorem original_boundary_covariance_shared {K : Law} {α γ ρ : ℝ} {Φ : FM → ℝ}
    (law : Local17.Physical.actualLaw.{v} K α γ)
    (sp : Unified.JointTransport.Rigidity.Spectral K (PScale α γ) ρ Φ)
    (reg : ∃ D θ : ℝ, 0 < θ ∧ Unified.Local17.Physical.spectralHolder Φ D θ) :
    ConditionalStatement.{v} α γ Φ ∧ KernelStatement K α γ Φ :=
  ⟨conditional_of_spectral_fields law sp.meas sp.weight reg,
    kernel_of_spectral_fields law sp.meas sp.weight reg⟩

#check @original_boundary_covariance
#check @original_boundary_covariance_shared
#print axioms focus_same
#print axioms weight_same
#print axioms holder_same
#print axioms powerIndex_same
#print axioms readQ_same
#print axioms focus_borel
#print axioms paperU_same
#print axioms ratio_iff
#print axioms conditional_of_spectral_fields
#print axioms kernel_of_spectral_fields
#print axioms original_boundary_covariance
#print axioms original_boundary_covariance_shared
end OriginalCovariance
end SHEUnified.BoundaryFive
