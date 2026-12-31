import Slices15
import Unified.Local18.LeftAbsorption
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

open TopologicalSpace
variable (S : PowerData μ F γ ν X u)

omit [F.IsRightContinuous] [F.IsComplete μ] in
theorem zero_start (path : Unified.Paths.WeakData μ F α 0 X u)
    (bound : ∀ t, (∫⁻ o, (X t o : Measure ℝ) univ ∂μ) ≤ (0 : ℝ≥0∞)) :
    ∀ᵐ o ∂μ, ∀ t, X t o = 0 := by
  have h (t : ℝ≥0) : ∀ᵐ o ∂μ, X t o = 0 := by
    have m : Measurable (fun o => (X t o : Measure ℝ) univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp
        (measurable_subtypeVal.comp (path.adapted.measurable))
    filter_upwards [(lintegral_eq_zero_iff m).mp (le_zero_iff.mp (bound t))] with o ho
    exact FiniteMeasure.toMeasure_injective (Measure.measure_univ_eq_zero.mp ho)
  filter_upwards [path.cadlag,ae_all_iff.mpr (fun i => h (denseSeq ℝ≥0 i))] with o hy e t
  by_contra ne
  obtain ⟨i,_,n⟩ := Unified.Local18.positive_dense hy ne
  exact n (e i)

theorem zero_sq (path : Unified.Paths.WeakData μ F α ν X u)
    (hz : ∀ᵐ o ∂μ, ∀ t, X t o = 0) (T : ℝ≥0) :
    ∀ᵐ o ∂μ, Integrable (en u 2 o) (Unified.Clock.spaceTime T) := by
  filter_upwards [weak_density path T,hz] with o ho zero
  have m : Measurable (fun p : ℝ × ℝ => field u (p.1,o) p.2) :=
    (actual_meas path.predictable).comp
      (show Measurable (fun p : ℝ × ℝ => ((p.1,o),p.2)) by fun_prop)
  have e : ∀ᵐ p ∂Unified.Clock.spaceTime T, field u (p.1,o) p.2 = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun m measurable_const)).mpr
    filter_upwards [ho] with t ht
    have mt : Measurable (fun y => (u t.toNNReal o y : ℝ≥0∞)) := by
      simpa only [Function.comp_apply,field,ENNReal.ofReal_coe_nnreal] using
        (m.comp (show Measurable (fun y : ℝ => (t,y)) by fun_prop)).ennreal_ofReal
    have en : Unified.Paths.densityMeasure (u t.toNNReal o) = 0 := by
      rw [←ht,zero]; rfl
    filter_upwards [(withDensity_eq_zero_iff mt.aemeasurable).mp en] with y hy
    change (u t.toNNReal o y : ℝ≥0∞) = 0 at hy
    change (u t.toNNReal o y : ℝ) = 0
    exact_mod_cast hy
  refine (integrable_zero _ _ _).congr ?_
  filter_upwards [e] with p hp
  simp [en,hp,Real.rpow_two]

include S in
theorem separated_live (ne : ν ≠ 0) :
    ∀ᵐ o ∂μ, Absorbs X o := by
  have h : ∀ᵐ o ∂μ, Unified.Local18.MassSeparated (fun t => X t o) := by
    cases S with
    | gaussian W H =>
      exact Unified.Local18.white_mass_separated ((SHEClosed.Actual.Regularity.gaussian_iff ne).mpr H)
    | stable d N H =>
      exact Unified.Local18.jump_mass_separated ((SHEClosed.Actual.Regularity.stable_iff ne).mpr H)
  filter_upwards [h] with o ho
  exact fun s t le e => Unified.Local18.absorbs_zero ho s (Or.inl e) t le
