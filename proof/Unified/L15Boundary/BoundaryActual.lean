import Unified.L15Boundary.SelectSpectrum

/-! Each result takes the very witness of the paper, not a newly chosen
eigenfunction. The kernel and path covariance estimates share constants. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ η : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
open Unified.Theory14
set_option maxHeartbeats 2500000


theorem boundary_hit_original (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    HitConclusion.{v} α γ ρ :=
  (boundaries_of_paper ha hg (witness_in_universe ha hg w)).hit

theorem boundary_mass_original (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    MassConclusion.{v} α γ ρ Φ :=
  (boundaries_of_paper ha hg (witness_in_universe ha hg w)).mass

theorem boundary_covariance_original (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ (π : FM) (s r x y : ℝ),
      0 < s → r ∈ Icc (s/2) s → x ≠ y →
      |covAt (K (s-r).toNNReal π) Φ r (scaling α γ) x y| ≤
        covCost π s (scaling α γ) x y C c) ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      Power P F α γ μ X u → ∀ T s r x y : ℝ,
      0 < s → s ≤ T → r ∈ Icc (s/2) s → x ≠ y →
      let k := scaling α γ
      let f := atZoom Φ X k r T x
      let g := atZoom Φ X k r T y
      let t := (T-s).toNNReal
      ∀ᵐ w ∂P, |P[f*g | F t] w - P[f | F t] w * P[g | F t] w| ≤
        covCost (X t w) s k x y C c := by
  have law : Local17.Physical.actualLaw.{v} K α γ :=
    law_of_paper ha hg (witness_in_universe ha hg w)
  have sp := spectrum_of_paper w
  obtain ⟨D,θ,hθ,reg⟩ := sp.holder
  obtain ⟨C,c,hC,hc,bd⟩ := boundary_covariance_kernel law sp.meas sp.dom hθ reg
  refine ⟨C,c,hC,hc,bd,?_⟩
  intro Ω m P ip F rc fc μ X u sol T s r x y hs st hr xy
  have data : Paths.PathData P F α μ X u ∧ backwardHeat P F X ∧
      (∀ t, Shift.Transition P F X t (K t)) := by
    rcases power_kernel law sol with ⟨W,h,rfl,rfl⟩ | ⟨a,N,h,rfl,rfl⟩
    · exact ⟨Regularity.gaussian_paths h,gaussianBackwardHeat h,
        (Local17.Zoom.start_of_weak h).state_transition⟩
    · exact ⟨Regularity.stable_paths h,stableBackwardHeat h,
        (Local17.Zoom.Jump.start_of_local h).state_transition⟩
  dsimp only
  have p := cov_projection data.1 data.2.1 data.2.2 sp.meas sp.dom
    ((half_pos hs).trans_le hr.1) hr.2 st (scaling α γ) x y
  filter_upwards [p] with w hw
  rw [hw]
  exact bd _ s r x y hs hr xy

theorem all_boundary_estimates (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    let s := selectSpectrum ha hg
    Group12.PaperWitness.{v} α γ s.kernel s.rho s.eigenfunction s.extension ∧
    HitConclusion.{v} α γ s.rho ∧
    KernelCovariance s.kernel α γ s.eigenfunction ∧
    PathCovariance.{v} α γ s.eigenfunction ∧
    MassConclusion.{v} α γ s.rho s.eigenfunction := by
  let s := selectSpectrum ha hg
  have h := Selected.conclusions.{v} s ha hg
  exact ⟨witness_in_universe ha hg s.witness,h.hit,h.kernel,h.covariance,h.mass⟩

end SHEUnified.BoundaryFive
