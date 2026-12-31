import Unified.Theory05.BorelAverage

noncomputable section
namespace Theory05.Walsh.Shift.Borel
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
  {Y : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {s : ℝ≥0} {K C : ℝ} {f : ℝ → ℝ}

theorem extension (hy : Measurable Y) (h : Tests Q Y μ s K) :
    Integrable (fun ω => (Y ω : Measure ℝ).real univ) Q ∧
    ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → BddAbove (range f) →
      Measurable (fun ω => pair (Y ω) f) ∧
      Integrable (fun ω => pair (Y ω) f) Q ∧
      Measurable (convolve f s) ∧ Integrable (convolve f s) (μ : Measure ℝ) ∧
      (∫ ω, pair (Y ω) f ∂Q) ≤ Real.exp K * pair μ (convolve f s) := by
  obtain ⟨hfin,hi⟩ := mass hy h
  refine ⟨hi,?_⟩
  intro g hg hp hbd
  obtain ⟨b,hb⟩ := hbd
  have hl (x) : g x ≤ b := hb (mem_range_self x)
  have hm := pair_meas hy hg hp
  have hpos : 0 ≤ᵐ[Q] (fun ω => pair (Y ω) g) := ae_of_all _ fun _ => integral_nonneg hp
  have hg' : Integrable (fun ω => pair (Y ω) g) Q := by
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpos).mpr ?_⟩
    rw [← average_read Q hy hg hp hl]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mp
      (bounded_int hg hp hl (average Q Y)).hasFiniteIntegral
  refine ⟨hm,hg',heat_meas hg hp s,heat_int hg hp hl s μ,?_⟩
  let _ := target_finite μ s K
  have hd : (∫⁻ x, ENNReal.ofReal (g x) ∂average Q Y) ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂target μ s K :=
    lintegral_mono' (order (smooth hy h)) le_rfl
  rw [average_read Q hy hg hp hl,← ofReal_integral_eq_lintegral_ofReal hg' hpos,
    target_read hg hp hl] at hd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos K).le
    (integral_nonneg fun x => integral_nonneg fun z => hp _))).mp hd

end Theory05.Walsh.Shift.Borel

namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set SheTheorem Unified Unified.Gaussian
open scoped NNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

/-- Candidate v8 short-spatial-control-proof, lines 30–35. One tilted
law works for all fixed times, including zero, and all bounded
nonnegative Borel tests. Total mass integrability follows from smooth tests. -/
theorem white_tilted_borel_mean (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (A : ℝ →ᵇ ℝ) (hs : HasCompactSupport A)
    (N : ℝ) {δ : ℝ≥0} (hd : δ ∈ Ioc 0 1) :
    let pk := kernel_pred A.continuous.measurable sol.paths.predictable γ N δ
    let lk := kernel_local P A.continuous hs u sol.admissible.2.le N δ
    let Z := likelihood W pk lk
    let Q := law P (Z δ)
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    ∀ s ≤ δ, Integrable (fun ω => (X s ω : Measure ℝ).real univ) Q ∧
      ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → BddAbove (range f) →
        Measurable (fun ω => pair (X s ω) f) ∧
        Integrable (fun ω => pair (X s ω) f) Q ∧
        Measurable (Borel.convolve f s) ∧ Integrable (Borel.convolve f s) (μ : Measure ℝ) ∧
        (∫ ω, pair (X s ω) f ∂Q) ≤ Real.exp ‖A‖ * pair μ (Borel.convolve f s) := by
  intro pk lk Z Q
  obtain ⟨hq,hQ,hP,ht⟩ := white_tilted_heat_mean W sc reg sol A hs N hd
  exact ⟨hq,hQ,hP,fun s hst =>
    Borel.extension (Y := X s) sol.paths.adapted.measurable (ht s hst)⟩

end Theory05.Walsh.Shift
