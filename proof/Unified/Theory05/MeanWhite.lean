import Unified.Theory05.MeanBound

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}

variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {f : ℝ →ᵇ ℝ} {T : ℝ≥0}
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  (W : WhiteNoise P F)

/-- Candidate v8 short-spatial-control-proof, white branch. The new
law is fixed before the observation time and the spatial test. -/
theorem white_tilted_heat_mean (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (A : ℝ →ᵇ ℝ) (hs : HasCompactSupport A)
    (N : ℝ) {δ : ℝ≥0} (hd : δ ∈ Ioc 0 1) :
    let pk := kernel_pred A.continuous.measurable sol.paths.predictable γ N δ
    let lk := kernel_local P A.continuous hs u sol.admissible.2.le N δ
    let Z := likelihood W pk lk
    let Q := law P (Z δ)
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ s ≤ δ, ∀ f : ℝ →ᵇ ℝ, Gaussian.IsTest f → (∀ y, 0 ≤ f y) →
      Integrable (fun ω => pair (X s ω) f) Q ∧
      (∫ ω, pair (X s ω) f ∂Q) ≤ Real.exp ‖A‖ * pair μ (heat f s) := by
  intro pk lk Z Q
  obtain ⟨_,_,hq,hQ,hP,hc,path,V,hv,hw⟩ := short_weak W sc reg sol A.continuous hs N δ
  refine ⟨hq,hQ,hP,?_⟩
  intro s hst g hg hp
  exact Mean.of_tilted V (K := ‖A‖) reg hQ hP hv A.continuous hs sol.admissible sol.nonzero path hw
    (fun y => by simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm y)
    hd.1 hst (g.continuous.integrable_of_hasCompactSupport hg.2) hp

end Theory05.Walsh.Shift
