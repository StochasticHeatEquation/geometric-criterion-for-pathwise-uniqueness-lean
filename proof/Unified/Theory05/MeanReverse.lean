import Unified.Theory05.MeanDamp

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {f : ℝ →ᵇ ℝ} {T : ℝ≥0}


variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [F.IsRightContinuous]
  [F.IsComplete P] [F.IsComplete Q] (W : WhiteNoise P F) (V : WhiteNoise Q F)
  {A : ℝ → ℝ} {N : ℝ} {δ : ℝ≥0}

/-- Reduce the tilted test extension to Foundation's backward heat theorem.
This uses the reverse absolute continuity on the weak identity and on the
energy clock. No backward test is required as an input. -/
theorem recover (reg : ContinuousEnergy F P) (hQ : Q ≪ P) (hP : P ≪ Q)
    (hv : V.value = Noise.value W (kernel A u γ N δ))
    (ha : Continuous A) (hs : HasCompactSupport A)
    (hγ : 1 / (2:ℝ) ≤ γ ∧ γ < 1) (hne : μ ≠ 0)
    (path : Paths.PathData Q F 2 μ X u)
    (hw : ∀ g hg, Tilted V γ μ X u path.predictable A N δ g hg) :
    Gaussian.Solution W γ μ X u := by
  refine ⟨hγ,hne,paths hP path,?_⟩
  intro g hg
  obtain ⟨hi,lq,he⟩ := hw g hg
  let H := Gaussian.integrand γ u (fun p => g p.2)
  have ph : PredictableField F H :=
    Gaussian.predictable_integrand path.predictable γ (hg.1.continuous.measurable.comp measurable_snd)
  let lh : LocallySquareIntegrable P H := fun t => (lq t).filter_mono hP.ae_le
  have pk := kernel_pred ha.measurable path.predictable γ N δ
  have lk := kernel_local P ha hs u hγ.2.le N δ
  have hr := (local_shift W V reg hQ hv pk lk ph lh).2.2
  refine ⟨hi,lh,?_⟩
  apply Filter.Eventually.filter_mono hP.ae_le
  filter_upwards [hr,he] with ω hh hh' t
  obtain ⟨h1,h2,h3,_,h5⟩ := hh' t
  refine ⟨h1,h2,h3,?_⟩
  rw [h5,(hh.2 t).2,extra_eq A u γ,integral_const_mul,cov,mul_add,← add_assoc]

end Mean
end Theory05.Walsh.Shift
