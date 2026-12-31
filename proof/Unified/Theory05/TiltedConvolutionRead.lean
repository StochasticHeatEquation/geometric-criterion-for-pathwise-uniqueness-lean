import Unified.Theory05.TiltedConvolutionDrift

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal
namespace Convolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ → ℝ} {γ N : ℝ} {δ T : ℝ≥0}

open Unified.Local16

def Formula (T : ℝ≥0) (hT : (T:ℝ) ≤ 1) (μ : FiniteMeasure ℝ) (u : Paths.Field Ω)
    (A : ℝ → ℝ) (N : ℝ) (δ : ℝ≥0) (J : ℝ≥0 → Ω → Space) (ω : Ω) : Prop :=
  ∃ (hu : MemLp (field T u ω) 2 volume) (hf : MemLp (force A u N δ T ω) 2 volume),
    hu.toLp _ = init T μ + J T ω + Volterra.op hT (hf.toLp _) ∧
    (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) =ᵐ[Clock.spaceTime T]
      fun p => HeatStart.evolve μ p.1 p.2 + (J T ω) p +
        ∫ q, Volterra.kernel T p q * force A u N δ T ω q

theorem read_formula (ht : T ≤ δ) (hT : (T:ℝ) ≤ 1)
    (ha : Continuous A) (hs : HasCompactSupport A)
    (hp : Paths.PredictableField F.predictable u)
    {M J : ℝ≥0 → Ω → Space} {ω : Ω} (hr : Represents T μ u M ω)
    (hi : Integrable (term T γ u A N δ ω) (slab T))
    (he : M T ω = J T ω + Real.sqrt 2 • ∫ q, term T γ u A N δ ω q ∂slab T) :
    Formula T hT μ u A N δ J ω := by
  have hl := force_mem ha hs hp N δ hr.1
  rw [correction ht hT ha hp hl hi] at he
  refine ⟨hr.1,hl,?_,hr.2.2.trans ?_⟩
  · apply Lp.ext
    exact hr.1.coeFn_toLp.trans (hr.2.1.trans (by rw [he,add_assoc]))
  have hvol : ⇑(M T ω) =ᵐ[volume] fun p =>
      (J T ω) p + ∫ q, Volterra.kernel T p q * force A u N δ T ω q := by
    rw [he]
    filter_upwards [Lp.coeFn_add (J T ω) (Volterra.op hT (hl.toLp _)),
      Volterra.op_ae hT (hl.toLp _)] with p h₁ h₂
    rw [h₁,Pi.add_apply,h₂,Volterra.act]
    exact congrArg ((J T ω) p + ·) (integral_congr_ae
      (hl.coeFn_toLp.mono fun q hq => congrArg (Volterra.kernel T p q * ·) hq))
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae hvol] with p h
  rw [h,add_assoc]

end Convolution
end Theory05.Walsh.Shift
