import Unified.Theory05.TiltedConvolutionRead

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal
namespace Convolution
end Convolution
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ → ℝ} {γ N : ℝ} {δ T : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  (W : WhiteNoise P F)

/-- Candidate v8 short-spatial-control-proof, Gaussian branch. The
tilted law and shifted white noise are fixed before choosing the time
window. The process on that window is normalized as in Tail.Walsh. -/
theorem white_tilted_convolution (sc : Scalar W) (reg : ContinuousEnergy F P)
    (sol : Gaussian.Solution W γ μ X u) (ha : Continuous A) (hs : HasCompactSupport A)
    (_hN : 0 < N) (hd : δ ∈ Ioo 0 1) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable sol.paths.predictable γ N δ
    let lk := kernel_local P ha hs u sol.admissible.2.le N δ
    let Q := law P (likelihood W pk lk δ)
    ∃ _hq : IsProbabilityMeasure Q, ∃ hQ : Q ≪ P, P ≪ Q ∧
      ∃ _hc : F.IsComplete Q, ∃ V : WhiteNoise Q F, V.value = Noise.value W K ∧
        (∀ f (hf : Gaussian.IsTest f), Tilted V γ μ X u sol.paths.predictable A N δ f hf) ∧
        ∀ T ∈ Ioc 0 δ, ∃ hT : (T:ℝ) ≤ 1, ∃ J,
          Tail.Walsh V basis (integrand_pred sol.paths.predictable T γ)
            ((gaussian_clock sol T).filter_mono hQ.ae_le) J ∧
          ∀ᵐ ω ∂Q, Convolution.Formula T hT μ u A N δ J ω := by
  intro K pk lk Q
  obtain ⟨_,_,hq,hQ,hP,hc,_,V,hv,hw⟩ := short_weak W sc reg sol ha hs N δ
  refine ⟨hq,hQ,hP,hc,V,hv,hw,?_⟩
  intro t ht
  have hT : (t:ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (ht.2.trans hd.2.le)
  have ph := integrand_pred sol.paths.predictable t γ
  have lh := gaussian_clock sol t
  obtain ⟨M,hM,hr⟩ := gaussian_mild sol t
  obtain ⟨J,hJ⟩ := Tail.walsh_exists basis V ph (lh.filter_mono hQ.ae_le)
  have he := Vector.window_pair W V basis reg hQ hv pk lk ph lh hM hJ
  refine ⟨hT,J,hJ,?_⟩
  filter_upwards [hr.filter_mono hQ.ae_le,he] with ω h₁ h₂
  exact Convolution.read_formula ht.2 hT ha hs sol.paths.predictable h₁ (h₂ t).1 (h₂ t).2

end Theory05.Walsh.Shift
