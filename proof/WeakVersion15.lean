import Box14
import StoppedShapeCertificateTime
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

omit [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ] in
theorem weak_version (path : Unified.Paths.WeakData μ F α ν X u) (ha : 0 < a) (hj : 0 ≤ j)
    (hi : ∀ᵐ o ∂μ, Integrable (en u j o) (Unified.Clock.spaceTime T))
    (hs : ∀ᵐ o ∂μ, Integrable (en u 2 o) (Unified.Clock.spaceTime T)) :
    ∃ D : PathData Ω, IsSFiniteKernel D.m ∧ D.T = T ∧
      ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o := by
  classical
  let Good (o : Ω) := IsCadlag (fun t => X t o) ∧
    Integrable (en u j o) (Unified.Clock.spaceTime T) ∧
    Integrable (en u 2 o) (Unified.Clock.spaceTime T)
  have hg : ∀ᵐ o ∂μ, Good o := path.cadlag.and (hi.and hs)
  obtain ⟨N,hn,mn,zn⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  let E := Nᶜ
  have me : MeasurableSet E := mn.compl
  have he (o : Ω) (ho : o ∈ E) : Good o := by
    by_contra bad
    exact ho (hn bad)
  let Y : Unified.Paths.Process Ω := fun s => E.indicator (X s)
  have my (s : ℝ≥0) : Measurable (Y s) := (path.adapted.measurable).indicator me
  have cy (o : Ω) : IsCadlag (fun t => Y t o) := by
    by_cases ho : o ∈ E
    · simpa only [Y,indicator_of_mem ho] using (he o ho).1
    simp only [Y,indicator_of_notMem ho]
    exact ⟨fun _ => continuousWithinAt_const,fun _ => ⟨0,tendsto_const_nhds⟩⟩
  let K : Kernel (ℝ × Ω) ℝ :=
    ⟨fun p => (Y p.1.toNNReal p.2 : Measure ℝ),
      measurable_subtypeVal.comp (measurable_joint Y my cy)⟩
  have mm (s : ℝ≥0) : Measurable (fun o => ((Y s o).mass : ℝ)) := by
    have g : Measurable (fun o => (Y s o : Measure ℝ) univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtypeVal.comp (my s))
    simpa only [← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using g.ennreal_toReal
  let D : PathData Ω := {
    m := K
    T := T
    hT := T.2
    Z := fun o t => anchor a (Y t.toNNReal o)
    mass := fun o t => (Y t.toNNReal o).mass
    Aj := tally u j E
    A₂ := tally u 2 E
    mz := fun t => (anchor_measurable ha).comp (my _)
    mm := fun t => mm _
    mj := tally_meas path.predictable me j
    m₂ := tally_meas path.predictable me 2
    rz := fun o t _ => ((anchor_continuous ha).tendsto _).comp (right_real (cy o) t)
    rm := fun o t _ => ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp (right_real (cy o) t)
    rj := fun o => tally_right (fun e => (he o e).2.1)
    r₂ := fun o => tally_right (fun e => (he o e).2.2)
  }
  have kfin (p : ℝ × Ω) : IsFiniteMeasure (K p) := by
    change IsFiniteMeasure (Y p.1.toNNReal p.2 : Measure ℝ)
    infer_instance
  refine ⟨D,finite_kernel K kfin,rfl,?_⟩
  have ae : ∀ᵐ o ∂μ, o ∈ E := by
    rw [ae_iff]
    simpa only [E,mem_compl_iff,not_not,ofPred_mem_eq] using zn
  filter_upwards [ae] with o ho
  have hy (s : ℝ≥0) : Y s o = X s o := indicator_of_mem ho _
  have hi' := (he o ho).2.1
  have hs' := (he o ho).2.2
  refine ⟨fun t => congrArg FiniteMeasure.toMeasure (hy t.toNNReal),
    rfl,?_,?_,tally_exact hj ho hi',tally_exact (by norm_num) ho hs',hi',hs'⟩
  · intro s _
    change anchor a (Y (s:ℝ).toNNReal o) = _
    rw [Real.toNNReal_coe,hy,anchor_eq ha]
  · intro s _
    change ((Y (s:ℝ).toNNReal o).mass:ℝ) = _
    rw [Real.toNNReal_coe,hy]
