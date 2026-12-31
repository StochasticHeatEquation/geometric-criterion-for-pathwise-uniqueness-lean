import CriticalLocalV8
import DF5R7Direct
import DF5R8Low
import DF5R8Windows
import RigidClosure.LevelExtension
import RigidClosure.AbsorbedOriginal

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex actualLaw realizedHeat)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.RootAux (Admissible)
open Unified.Local17
open Unified.DotTakeover.BoxTail (Kbox SpectralExtension)
open SHEClosed.Actual.Regularity

universe w z v q

set_option maxHeartbeats 1800000
set_option maxRecDepth 2400

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {K : Law} {Φ : FM → ℝ}

open SHEUnified.R5B (S levelMetric vague_level_metric_equiv)
open Unified.JointTransport
open SHEUnified.Group11.Fibre.DF5

/-- Read each positive level independently. Away from the level our
auxiliary function can be set to zero, and no compatibility is needed. -/
theorem levels_of_extension (h : SpectralExtension Φ) : Rigidity.levelExtensions Φ := by
  classical
  obtain ⟨G,hc,agree⟩ := h
  intro L hL
  let _ := levelMetric L
  let g (μ : Measure ℝ) :=
    if u : IsLocallyFiniteMeasure μ ∧ Theory06.Vague.withinY μ L then G L ⟨μ,u⟩ else 0
  have eq (u : S L) : g u.val = G L u := by
    dsimp only [g]
    rw [dite_eq_left u.property]
  refine ⟨g,?_,?_⟩
  · intro μ hμ
    let x : Theory06.Vague.Part L := ⟨μ,hμ⟩
    exact (eq (SHEUnified.R5B.finite L x)).trans (agree L x)
  intro a μ fa fμ wa wμ cv
  let s : ℕ → S L := fun n => ⟨a n,fa n,wa n⟩
  let x : S L := ⟨μ,fμ,wμ⟩
  have hs := (vague_level_metric_equiv L s x).mpr cv
  change Tendsto (fun n => g (s n).val) atTop (𝓝 (g x.val))
  simp_rw [eq]
  exact ((hc L hL).tendsto x).comp hs

theorem Witness.rigid (H : Witness K k σ Φ) : Rigidity.Spectral K k σ Φ :=
  Rigidity.spectral_of_actual_witness H.range H.measurable H.dom H.positive H.eigen

theorem Witness.width (H : Witness K k σ Φ) :
    ∃ C : ℝ, unitWeight K k σ (256 * 402) (1/4) C := by
  obtain ⟨C,_,q⟩ := H.quarter (D := 256*402) (by norm_num)
  exact ⟨C,q⟩

/-- These are the only estimates needed for integration. The L16
proof uses its full local estimates at the two nonzero starts. -/
theorem integrated_from_levels (law : actualLaw.{z} K α γ)
    (e : Rigidity.Spectral K (powerIndex α γ) σ Φ)
    (width : ∃ C : ℝ, unitWeight K (powerIndex α γ) σ (256*402) (1/4) C)
    (levels : Rigidity.levelExtensions Φ) : Integrated.{w} α γ σ := by
  intro μ hμ S mS Q p G r c d A B f g x y τ T hτ lt
  cases d with
  | white W =>
    rcases law with ⟨hg,_,rfl,_⟩|⟨a,_,h,_,_⟩
    · have fixed : AbsorbedAt.{0} .white γ levels.charts := by
        intro L _
        exact Rigidity.absorbed_fixed_actual (i:=none) hg levels.charts e.meas e.weight
          (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1)
      have hi := white_integrated_chart.{w,z} hg e width levels.charts fixed
        (white_positive_all γ)
        (white_window_low hg (Local20.threshold_pos 2 (Tail.gaussConst 1)))
      exact (hi μ hμ W x y τ T hτ lt).2
    exact (a.property.2.ne h.symm).elim
  | @marked b D =>
    rcases law with ⟨_,h,_,_⟩|⟨a,hg,h,rfl,_⟩
    · exact (b.property.2.ne h).elim
    have hab : b = a := Subtype.ext h
    subst a
    have fixed : AbsorbedAt.{w} (.jump b) γ levels.charts := by
      intro L _
      exact Rigidity.absorbed_fixed_actual (i:=some b) hg levels.charts e.meas e.weight
        (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1)
    have hi := jump_integrated_chart.{w,z} b hg e width levels.charts fixed
      (jump_window_low b hg (cutoff_pos b))
    exact (hi μ hμ D x y τ T hτ lt).2

/-- Real little-o for the exact exponent of the given V8 witness. -/
theorem integrated_actual : IntegratedLemma.{w,z} α γ :=
  fun _ law _ _ H => integrated_from_levels law H.rigid H.width
    (levels_of_extension H.extension)

/-- A witness at one physical law suffices. The only input apart from
its eigenfunction, extension and probe is the width at 256 times 402. -/
theorem critical_of_eigenfunction (law : actualLaw.{z} K α γ)
    (e : Rigidity.Spectral K (powerIndex α γ) σ Φ)
    (width : ∃ C : ℝ, unitWeight K (powerIndex α γ) σ (256*402) (1/4) C)
    (levels : Rigidity.levelExtensions Φ)
    (probe : ProbeBounds K (powerIndex α γ) σ)
    (ret : ReturnExponent.{v} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  unique_of_probe law probe (integrated_from_levels law e width levels) ret threshold

/-- Original critical-proof with a single V8 witness at any actual law.
The boundary condition is retained. The return condition alone suffices. -/
theorem critical_of_witness (law : actualLaw.{z} K α γ)
    (H : Witness K (powerIndex α γ) σ Φ) (_range : ρ ∈ Ioo (0:ℝ) (1/2))
    (ret : ReturnExponent.{v} α γ ρ) (_boundary : BoundaryExponent.{q} α γ ρ)
    (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  critical_of_eigenfunction law H.rigid H.width (levels_of_extension H.extension)
    H.probe ret threshold

/-- Original critical-proof, conditional only on spectral.tex. -/
theorem critical_of_spectral (ha : Admissible α γ) (spec : Spectral.{z} α γ)
    (range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} α γ ρ)
    (boundary : BoundaryExponent.{q} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  critical ha spec integrated_actual range ret boundary threshold

/-- The white noise endpoint used by the production project. -/
theorem critical_gaussian (ha : Admissible 2 γ) (spec : Spectral.{z} 2 γ)
    (range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} 2 γ ρ)
    (boundary : BoundaryExponent.{q} 2 γ ρ) (threshold : 1 ≤ powerIndex 2 γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  fun μ hμ => to_white (critical_of_spectral ha spec range ret boundary threshold μ hμ)

/-- Both equivalent forms of the marked noise endpoint. -/
theorem critical_stable (a : Stable.Index) (ha : Admissible a.val γ)
    (spec : Spectral.{z} a.val γ) (range : ρ ∈ Ioo (0:ℝ) (1/2))
    (ret : ReturnExponent.{v} a.val γ ρ) (boundary : BoundaryExponent.{q} a.val γ ρ)
    (threshold : 1 ≤ powerIndex a.val γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  fun μ hμ => to_jump a (critical_of_spectral ha spec range ret boundary threshold μ hμ)

end CriticalGeometry.V8Critical
