import CriticalTimeV8
import SectionComparison

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex)
open SHEClosed.Actual.Regularity

universe w z v

set_option maxHeartbeats 1100000

attribute [local instance] slabTimeProb slabSpaceProb

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

/-- The exact integral and limit of integrated-error on each positive interval.
The inner error here is the conditional expectation itself, section by
section. The lemma below permits any joint version supplied by comparison. -/
def IntegratedError (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k ρ : ℝ) : Prop :=
  ∀ τ T : ℝ, 0 < τ → τ < T →
    Tendsto (fun n => (∫ s in Icc τ T, spatialError P
      (sectionError P F X Y u v k) n s) / scale n ^ ρ) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
/-- Changing to any of the joint versions does not affect the ratios
eventually. Earlier indices with 400 hₙ ≥ τ are irrelevant to the limit. -/
theorem integrated_iff {E : ℕ → ℝ → ℝ → Ω → ℝ}
    (ei : errorInput P F X Y u v k E) :
    IntegratedError P F X Y u v k ρ ↔
    ∀ τ T : ℝ, 0 < τ → τ < T →
      Tendsto (fun n => (∫ s in Icc τ T, spatialError P E n s) / scale n ^ ρ)
        atTop (𝓝 0) := by
  have eq (τ T : ℝ) (hτ : 0 < τ) :
      (fun n => (∫ s in Icc τ T, spatialError P
        (sectionError P F X Y u v k) n s) / scale n ^ ρ) =ᶠ[atTop]
      fun n => (∫ s in Icc τ T, spatialError P E n s) / scale n ^ ρ := by
    filter_upwards [scalesSmall hτ] with n hn
    have sub : Icc τ T ⊆ Ioi (400 * scale n) :=
      fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
    apply congrArg (fun z : ℝ => z / scale n ^ ρ)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (ei n).2] with s es
    apply integral_congr_ae
    filter_upwards [es] with x ex
    apply congrArg (fun z : ℝ => weight x * z)
    exact integral_congr_ae (ex.symm.mono fun _ e => congrArg (fun z : ℝ => max z 0) e)
  exact ⟨fun h τ T a b => (h τ T a b).congr' (eq τ T a),
    fun h τ T a b => (h τ T a b).congr' (eq τ T a).symm⟩

/-- Deterministic conclusion for the actual weighted gap. All unweighted
time integrability and all comparison versions are constructed internally. -/
theorem gap_zero (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (threshold : 1 ≤ k + ρ) (small : IntegratedError P F X Y u v k ρ) :
    ∀ᵐ s ∂volume.restrict (Ioi 0), meanGap P (realPath X) (realPath Y) s = 0 := by
  obtain ⟨E,ei⟩ := error_sequence px py k
  have little := (integrated_iff ei).mp small
  have comparison := weighted_sequence px py mx my ei
  have loc := gapLocally px py mx my
  have initial := initialByVariation vx.1 vy.1 vx.2 vy.2
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (s) : 0 ≤ meanGap P (realPath X) (realPath Y) s :=
    integral_nonneg fun _ => gap_nonneg _ _
  refine positiveTimeCover fun a b ha hab =>
    distributionZeroOn loc pos initial
      (criticalDistribution loc scalePos ht threshold ?_) ha hab
  intro τ T hτ hT
  rcases hT.eq_or_lt with rfl|hlt
  · exact ⟨fun _ _ => 0, by simp, by simp⟩
  refine ⟨spatialError P E,little τ T hτ hlt,?_⟩
  filter_upwards [scalesSmall hτ] with n hn
  have h : 400 * scale n < τ := by linarith [scalePos n]
  refine ⟨interval_integrable px py mx my ei n h,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    ((Icc_subset_Ioi_iff hlt.le).mpr h) (comparison n)] with s hs
  exact ⟨integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun _ => le_max_right _ _),hs⟩

/-- Select countably many deterministic good times, then use right
continuity on a single event. No joint version of the path equality event
and no assumption on a null set of exceptional times are required. -/
theorem critical_paths (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (threshold : 1 ≤ k + ρ) (small : IntegratedError P F X Y u v k ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  have zero := gap_zero px py mx my vx vy threshold small
  have eq : ∀ᵐ s ∂volume.restrict (Ioi 0), ∀ᵐ w ∂P, realPath X w s = realPath Y w s := by
    filter_upwards [zero,ae_restrict_mem measurableSet_Ioi] with s hz hs
    have dz := (integral_eq_zero_iff_of_nonneg (fun _ => gap_nonneg _ _)
      (gapAtTime px py mx my hs).1).mp hz
    exact dz.mono fun _ h => gap_separates h
  have right := ((rightOfPath px).and (rightOfPath py)).mono
    (fun _ h t ht => And.intro (h.1 t ht) (h.2 t ht))
  filter_upwards [denseAgreement right eq] with w hw
  intro t
  simpa only [realPath,Real.toNNReal_coe] using hw t t.2

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Same white random measure and filtration. The only analytic argument
left open for this pair is the exact integrated-error limit. -/
theorem critical_white_pair {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (px : Gaussian.WeakSolution W γ μ X u) (py : Gaussian.WeakSolution W γ μ Y v)
    (threshold : 1 ≤ powerIndex 2 γ + ρ)
    (small : IntegratedError P F X Y u v (powerIndex 2 γ) ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  obtain ⟨mx,vx⟩ := gaussianMassVariation px
  obtain ⟨my,vy⟩ := gaussianMassVariation py
  exact critical_paths ((gaussian_iff hμ).mpr px).paths ((gaussian_iff hμ).mpr py).paths
    mx my vx vy threshold small

/-- Both weak solutions are driven by the very same marked PRM. -/
theorem critical_jump_pair {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hμ : μ ≠ 0)
    (px : Stable.LocalWeakSolution D γ μ X u) (py : Stable.LocalWeakSolution D γ μ Y v)
    (threshold : 1 ≤ powerIndex a.val γ + ρ)
    (small : IntegratedError P F X Y u v (powerIndex a.val γ) ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  obtain ⟨mx,vx⟩ := stableMassVariation px
  obtain ⟨my,vy⟩ := stableMassVariation py
  exact critical_paths ((stable_iff hμ).mpr px).paths ((stable_iff hμ).mpr py).paths
    mx my vx vy threshold small

end CriticalGeometry.V8Critical
