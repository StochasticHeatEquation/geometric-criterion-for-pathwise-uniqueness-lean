import Unified.Local17.ProcessHeat
import Unified.Local17.JointFromScaling

/-! Interface to the state-only kernels in Unified.ResolveSemigroup.
white_from_state / jump_from_state supply the marginal, white_chapman /
jump_chapman the pointwise bind identity. They are not postulated here.
The remaining conditional input has the signature of QuarterHeat.backwardHeat. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

def atStart (K : Law) (α : ℝ) (μ : FM) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (p : Measure Ω) (F : Filtration ℝ≥0 m)
      (X : Paths.Process Ω) (u : Paths.Field Ω),
    IsProbabilityMeasure p ∧ Paths.PathData p F α μ X u ∧
    (∀ t, p.map (X t) = K t μ) ∧
    ∀ a d r z : ℝ, 0 ≤ a → 0 < d → 0 < r →
      let f := fun w => HeatStart.evolve (X (a+d).toNNReal w) r z
      Integrable f p ∧ p[f | F a.toNNReal] =ᵐ[p] fun w =>
        HeatStart.evolve (X a.toNNReal w) (d+r) z

variable {K : Law} {α k : ℝ} {μ : FM}

theorem atStart.zero (h : atStart.{v} K α μ) : K 0 μ = Measure.dirac μ := by
  obtain ⟨Ω,m,p,F,X,u,prob,path,law,_⟩ := h
  rw [← law,Measure.map_congr path.initial,Measure.map_const,measure_univ,one_smul]

theorem atStart.markov (h : ∀ μ, atStart.{v} K α μ) (t : ℝ≥0) : IsMarkovKernel (K t) := by
  refine ⟨fun μ => ?_⟩
  obtain ⟨Ω,m,p,F,X,u,prob,path,law,_⟩ := h μ
  rw [← law]
  exact ⟨by rw [Measure.map_apply path.adapted.measurable MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem atStart.heat (h : atStart.{v} K α μ) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    heatRead K s μ := by
  rcases hs.2.eq_or_lt with rfl|lt
  · have hm := moment_meas (by norm_num : (0:ℝ)<128)
    unfold heatRead
    rw [sub_self,Real.toNNReal_zero,h.zero,one_mul,
      show (1:ℝ)+127*1 = 128 by norm_num]
    exact ⟨measure_univ,integrable_dirac' hm.stronglyMeasurable (by finiteness),
      integral_dirac' _ _ hm.stronglyMeasurable⟩
  obtain ⟨Ω,m,p,F,X,u,prob,path,law,mean⟩ := h
  refine process_heatRead (F := F) (X := X) ⟨hs.1,lt⟩ path.initial
    path.adapted.measurable.aemeasurable (law _) ?_
  intro d r hd hr
  simpa only [zero_add,Real.toNNReal_zero] using mean 0 d r 0 le_rfl hd hr

theorem state_interface (starts : ∀ μ, atStart.{v} K α μ)
    (ck : ∀ μ t s, K (t+s) μ = (K t μ).bind (K s)) (z : scaling K k) :
    (∀ t, IsMarkovKernel (K t)) ∧ (∀ μ, K 0 μ = Measure.dirac μ) ∧
    (∀ t s, K s ∘ₖ K t = K (t+s)) ∧ jointLaw K ∧
    ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ := by
  let _ : IsMarkovKernel (K 1) := atStart.markov starts 1
  refine ⟨atStart.markov starts, fun μ => (starts μ).zero, ?_, joint_of_scaling z,
    fun s hs μ => (starts μ).heat s hs⟩
  intro t s
  ext μ A hA
  rw [Kernel.comp_apply,ck μ t s]

end Unified.Local17.Physical
