import Unified.Theory09.Walsh

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} [F.IsRightContinuous] [F.IsComplete P]

def residual (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (f : ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  Gaussian.pair (X s ω) f - Gaussian.pair μ f -
    (1/2:ℝ) * (∫ r in Ioc (0:ℝ) (s:ℝ), Gaussian.drift X f ω r)

def testField (u : Paths.Field Ω) (γ : ℝ) (f : ℝ → ℝ) :=
  Gaussian.integrand γ u (fun p => f p.2)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem test_pred (hu : Paths.PredictableField F.predictable u)
    (γ : ℝ) (hf : Gaussian.IsTest f) :
    PredictableField F (testField u γ f) :=
  Gaussian.predictable_integrand hu γ (hf.1.continuous.measurable.comp measurable_snd)

omit [F.IsComplete P] in
theorem test_mem (hu : Paths.PredictableField F.predictable u) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) {n : ℕ} (hle : σ ≤ energyStop (rootRate u (2*γ)) n)
    (hf : Gaussian.IsTest f) :
    MemLp (zeroExtendField (stopField σ (testField u γ f))) 2 (volume.prod (P.prod volume)) := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  refine (((pred_rootRate hu (2*γ)).memLp_energyStop (P := P) n).norm.const_mul B).mono'
    (((test_pred hu γ hf).stopField hσ).measurable_zeroExtend.aestronglyMeasurable) ?_
  filter_upwards with p
  by_cases hs : (p.1.toNNReal : WithTop ℝ≥0) ≤ σ p.2.1
  · simp only [zeroExtendField,stopField,testField,Gaussian.integrand,rootRate,
      show 2*γ/2 = γ by ring,hs,hs.trans (hle p.2.1),and_true]
    split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · simp only [zeroExtendField,stopField,hs,and_false,ite_false,ite_self,norm_zero]
    exact mul_nonneg hb (norm_nonneg _)

theorem test_residual (S : Gaussian.Solution W γ μ X u) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) {n : ℕ} (hle : σ ≤ energyStop (rootRate u (2*γ)) n)
    (hf : Gaussian.IsTest f) (t : ℝ≥0) :
    stoppedProcess (residual μ X f) σ t =ᵐ[P]
      fun ω => Real.sqrt 2 * integralUpTo W ((test_pred S.paths.predictable γ hf).stopField hσ)
        (test_mem S.paths.predictable hσ hle hf) t ω := by
  obtain ⟨_,hl,he⟩ := S.equation f hf
  filter_upwards [he,stopped_walsh W (test_pred S.paths.predictable γ hf) hl hσ
    (test_mem S.paths.predictable hσ hle hf) t] with ω hw hv
  rw [← hv]
  simp only [stoppedProcess,residual,(hw _).2.2.2]
  ring_nf
  rfl

theorem test_centered (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a (2*γ) n T t
    MemLp (stoppedProcess (residual μ X f) σ t) 2 P ∧
    (∫ ω, stoppedProcess (residual μ X f) σ t ω ∂P) = 0 := by
  intro σ
  have hσ := shapeStop_time S.paths ha (2*γ) n T t
  have hle : σ ≤ energyStop (rootRate u (2*γ)) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have he := test_residual S hσ hle hf t
  constructor
  · refine MemLp.ae_eq he.symm ?_
    exact (Lp.memLp (integralUpTo W ((test_pred S.paths.predictable γ hf).stopField hσ)
      (test_mem S.paths.predictable hσ hle hf) t)).const_mul (Real.sqrt 2)
  · rw [integral_congr_ae he,integral_const_mul,walsh_mean,mul_zero]

theorem test_cross (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    let v := fun e => zeroExtendField (timeWindow 0 t (stopField σ (testField u γ e)))
    (∫ ω, stoppedProcess (residual μ X f) σ t ω * stoppedProcess (residual μ X g) σ t ω ∂P) =
      2 * ∫ p, v f p * v g p ∂volume.prod (P.prod volume) := by
  intro σ v
  have hσ := shapeStop_time S.paths ha (2*γ) n T t
  have hle : σ ≤ energyStop (rootRate u (2*γ)) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have he := test_residual S hσ hle hf t
  have hd := test_residual S hσ hle hg t
  have hc := walsh_cross W ((test_pred S.paths.predictable γ hf).stopField hσ)
    ((test_pred S.paths.predictable γ hg).stopField hσ)
    (test_mem S.paths.predictable hσ hle hf) (test_mem S.paths.predictable hσ hle hg) t
  refine Eq.trans ?_ (congrArg (fun r : ℝ => 2 * r) hc)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he,hd] with ω he' hd'
  rw [he',hd',mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num)]

end Unified.Theory09
