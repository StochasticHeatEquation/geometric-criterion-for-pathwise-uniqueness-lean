import Unified.DotTakeover.NG.Cell
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

def heatDrift (X : Paths.Process Ω) (f : ℝ → ℝ) (p : Ω × ℝ) : ℝ :=
  (1/2:ℝ) * Gaussian.pair (preState X p) (deriv (deriv f))

def cov (u : Paths.Field Ω) (γ : ℝ) (f g : ℝ → ℝ) (p : (Ω × ℝ) × ℝ) : ℝ :=
  f p.2 * g p.2 * rate u (2*γ) p

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem bracket_integral (hu : Paths.PredictableField F.predictable u)
    {n : ℕ} (hle : σ ≤ energyStop (rootRate u (2*γ)) n)
    (hf : Gaussian.IsTest f) (r : ℝ≥0) (ω : Ω) :
    bracket u γ σ f r ω =
      ∫ s in Ioc (0:ℝ) (endTime σ r ω:ℝ), 2 * ∫ y, cov u γ f f ((ω,s),y) := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have ht := test_pred hu γ hf
  have hm := ht.measurable_spatialEnergy ω
  have hfin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n))
    (energy_bound hle hB r ω)
  rw [pathEnergy_stopField] at hfin
  change pathEnergy (testField u γ f) (endTime σ r ω) ω ≠ ∞ at hfin
  rw [bracket,realEnergy,pathEnergy_stopField,integral_const_mul]
  change 2 * (pathEnergy _ (endTime σ r ω) ω).toReal = _
  rw [pathEnergy,← integral_toReal hm.aemeasurable (ae_lt_top hm hfin)]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  have hy : Measurable (testField u γ f s.toNNReal ω) :=
    ht.comp (measurable_const (a := (s.toNNReal,ω)) |>.prodMk measurable_id)
  have he (y : ℝ) : cov u γ f f ((ω,s),y) = testField u γ f s.toNNReal ω y ^ 2 := by
    simp only [testField,Gaussian.integrand,cov,rate,leftField]
    rw [mul_pow,← Real.rpow_two (x := (u s.toNNReal ω y:ℝ) ^ γ),
      ← Real.rpow_mul (NNReal.coe_nonneg _),mul_comm γ,sq]
  simp only [he]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg _)
    (hy.pow_const 2).aestronglyMeasurable]
  simp only [spatialEnergy,Real.eNorm_eq_ofReal (sq_nonneg _)]

omit m in
theorem pair_add (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) (ν : FiniteMeasure ℝ) :
    Gaussian.pair ν (f + g) = Gaussian.pair ν f + Gaussian.pair ν g :=
  integral_add (hf.1.continuous.integrable_of_hasCompactSupport hf.2)
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem noise_add (H : Paths.PathData P F 2 μ X u) (σ : Ω → WithTop ℝ≥0)
    (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    ∀ᵐ ω ∂P, ∀ r, noise μ X σ (f+g) r ω = noise μ X σ f r ω + noise μ X σ g r ω := by
  have h₁ : deriv (f+g) = deriv f + deriv g := by
    funext x
    exact deriv_add (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)
  have h₂ : deriv (deriv (f+g)) = deriv (deriv f) + deriv (deriv g) := by
    rw [h₁]
    funext x
    exact deriv_add ((contDiff_infty_iff_deriv.mp hf.1).2.differentiable (by simp) x)
      ((contDiff_infty_iff_deriv.mp hg.1).2.differentiable (by simp) x)
  have h₃ : Gaussian.drift X (f+g) = fun ω s =>
      Gaussian.drift X f ω s + Gaussian.drift X g ω s := by
    funext ω s
    unfold Gaussian.drift
    rw [h₂,pair_add (second_test hf) (second_test hg)]
  filter_upwards [H.gaussian rfl,noise_eq H σ (f+g),noise_eq H σ f,noise_eq H σ g]
    with ω hc h h' h'' r
  have hd {v} (hv : Gaussian.IsTest v) (b : ℝ) :
      IntegrableOn (Gaussian.drift X v ω) (Ioc (0:ℝ) b) := by
    have hcont : Continuous (Gaussian.drift X v ω) :=
      (pair_cont (second_test hv)).comp (hc.comp continuous_real_toNNReal)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [h,h',h'']
  simp only [stoppedProcess,Theory09.residual,pair_add hf hg,h₃,
    integral_add (hd hf _) (hd hg _)]
  ring

theorem cov_integrable (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    Integrable (cov u γ f g) ((stopped P (shapeStop X u a (2*γ) n T t)).prod volume) :=
  (contraction_mean S ha n T t (.pure hf hg)).2.1

theorem heat_integrable (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    Integrable (heatDrift X f) (stopped P (shapeStop X u a (2*γ) n T t)) :=
  (stopped_test_integrable S.paths ha (2*γ) n T t (second_test hf)).const_mul _

end Unified.NG
