import Unified.L15Boundary.PhysicalDimension
import L14SpectralUniqueness

/-! Match any physical witness with the exponent used in the grid.
The log-gain input uses the root limit of the actual transition at b.
The two-sided estimate for the probe compares exponents across b. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
namespace SHEUnified.BoundaryFive
universe v u
variable {α γ ρ σ b c k : ℝ} {K : Law} {Φ Ψ : FM → ℝ} {G : Measure ℝ → ℝ}
set_option maxHeartbeats 2800000

theorem match_paper (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    K = (selectSpectrum ha hg).kernel ∧ ρ = rhoOf ha hg :=
  (witness_in_universe.{0,u} ha hg w).kernel_exponent (selectSpectrum ha hg).witness

theorem common_across_steps (p : Group12.Common K k b ρ Φ)
    (q : Group12.Common K k c σ Ψ) : ρ = σ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨l,L,hl,hL,first⟩,_⟩ := p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨d,D,hd,hD,second⟩,_⟩ := q
  exact le_antisymm
    (return_order one_pos hd hL fun x hx h => (second x ⟨hx,h⟩).1.trans (first x ⟨hx,h⟩).2)
    (return_order one_pos hl hD fun x hx h => (first x ⟨hx,h⟩).1.trans (second x ⟨hx,h⟩).2)

theorem actual_radius_limit (law : actualLaw.{0} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024)) :
    radiusLimit (transition K (powerIndex α γ) b)
      (radius (transition K (powerIndex α γ) b)) := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have heat (μ : FM) := ((actual_states law).1 μ).heat b ⟨hb.1,bi.2.le⟩
  obtain ⟨M,hM,drift⟩ := Group12.Ratio.actual_off law hb (survival_from_ordered law bi)
  apply radius_limit bi heat hM (Real.rpow_nonneg hb.1.le (3/2:ℝ))
  intro μ out
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  have ht := drift μ.val (fun h => out ⟨h.2,h.1⟩)
  rw [← restore_V,full_restored hb.1 (heat 0) mv,
    restoreZero_val,restoreZero_val] at ht
  exact ht

theorem paper_radius (w : Group12.PaperWitness.{u} α γ K ρ Φ G)
    (hb : b ∈ Ioc (0:ℝ) (1/1024)) :
    b ^ ρ = radius (transition K (powerIndex α γ) b) ∧
    radiusLimit (transition K (powerIndex α γ) b) (b ^ ρ) := by
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have surv := survival_from_ordered w.1 bi
  have tests := Group12.Slice.actual_tests w.1 bi
  obtain ⟨_,_,_,same⟩ := Group12.common_spectral w.1 hb surv tests
  obtain ⟨_,_,eq,_⟩ := Group12.discrete_from_local w.1 hb surv tests
  have e := common_across_steps w.2.2.2.1 same
  rw [e,eq]
  exact ⟨rfl,actual_radius_limit w.1 hb⟩

/-- The argument to VisitMicro.radius_of_actual, with its precise ρ.
The quantitative and boundary conclusions use the caller's Φ. -/
theorem common_physical (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    K = (selectSpectrum ha hg).kernel ∧ ρ = rhoOf ha hg ∧
    BoundaryConclusions.{v} K α γ ρ Φ ∧
    (∀ η, SomeReturn.{v} α γ η ↔ η = ρ) ∧
    (∀ b ∈ Ioc (0:ℝ) (1/1024), radiusLimit (transition K (powerIndex α γ) b) (b ^ ρ)) ∧
    (∃ b ∈ Ioo (0:ℝ) 1, radiusLimit (transition K (powerIndex α γ) b) (b ^ ρ)) := by
  obtain ⟨hk,hr⟩ := match_paper ha hg w
  refine ⟨hk,hr,physical_boundary_conclusions ha hg w,?_,fun _ hb => (paper_radius w hb).2,
    1/1024,by constructor <;> norm_num,(paper_radius w ⟨by norm_num,le_rfl⟩).2⟩
  intro η
  rw [hr]
  exact exact_return_iff ha hg

theorem selected_radius (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∀ b ∈ Ioc (0:ℝ) (1/1024),
      radiusLimit (transition (selectSpectrum ha hg).kernel (powerIndex α γ) b)
        (b ^ rhoOf ha hg) :=
  fun _ hb => (paper_radius (selectSpectrum ha hg).witness hb).2

end SHEUnified.BoundaryFive
