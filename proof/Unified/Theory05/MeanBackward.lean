import Unified.Theory05.MeanDamp

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {f : ℝ →ᵇ ℝ} {T : ℝ≥0}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
  (sol : Gaussian.Solution W γ μ X u)

def flow (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (t : ℝ≥0) (ω : Ω) :=
  pair μ (heat f T) + sol.noise t (backward T T f) ω

theorem read_back (hf : Integrable f) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, flow sol T f t ω = pair (X t ω) (heat f ((T:ℝ)-t)) := by
  have hg := backward_good T T f
  have hj := backward_good t T f
  have he (k : ℕ) : sol.part hg k t = sol.part hj k t := by
    unfold Gaussian.Solution.part integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp (sol.stopMem hg k) 0 t).toLp _ =
      (timeWindow_memLp (sol.stopMem hj k) 0 t).toLp _
    apply MemLp.toLp_congr _ _
    refine ae_of_all _ fun z => ?_
    rw [Solution.stopProduct γ u (backward T T f),Solution.stopProduct γ u (backward t T f)]
    by_cases h : z.1.toNNReal ∈ Ioc 0 t
    · have h' : z.1.toNNReal ∈ Ioc 0 T := ⟨h.1,h.2.trans ht⟩
      simp only [backward,onTime,indicator_of_mem h,indicator_of_mem h']
    · simp only [zeroExtendField,timeWindow,ite_eq_right h,ite_self,mul_zero]
  obtain ⟨J,op,hs⟩ := sol.operator t
  obtain ⟨_,_,hr⟩ := hs _ hj
  have hh : ∀ᵐ ω ∂P, pair (X t ω) (heat f ((T:ℝ)-t)) =
      pair μ (heat f T) + J (backward t T f) ω := by
    rcases ht.eq_or_lt with h|h
    · subst t
      simpa only [sub_self,show heat f 0 = f from funext (heat_zero f)] using
        op.terminal sol.paths.cadlag sol.paths.initial f hf
    exact op.smoothed_average sol.paths.cadlag sol.paths.initial (NNReal.coe_lt_coe.mpr h) f hf
  filter_upwards [hh,hr,sol.stopCover,ae_all_iff.mpr fun k => sol.noise_part hg k t,
    ae_all_iff.mpr fun k => sol.part_agrees hj k t] with ω hw hJ hc h1 h2
  obtain ⟨k,hk⟩ := (hc.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  rw [hw,hJ,flow,h1 k hk.le,he,h2 k hk.le]

theorem flow_cont (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (ω : Ω) :
    Continuous (fun t => flow sol T f t ω) :=
  continuous_const.add (sol.noise_continuous (backward_good T T f) ω)

theorem flow_nonneg (hf : Integrable f) (hpos : ∀ y, 0 ≤ f y) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ flow sol T f t ω := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  filter_upwards [ae_all_iff.mpr fun n => read_back sol hf (min_le_right (d n) T)] with ω h t ht
  have hc : IsClosed {r : ℝ≥0 | 0 ≤ flow sol T f (min r T) ω} :=
    isClosed_le continuous_const ((flow_cont sol T f ω).comp (continuous_id.min continuous_const))
  have hi : range d ⊆ {r : ℝ≥0 | 0 ≤ flow sol T f (min r T) ω} := by
    rintro _ ⟨n,rfl⟩
    change 0 ≤ flow sol T f (min (d n) T) ω
    rw [h n]
    exact integral_nonneg fun _ => integral_nonneg fun _ => hpos _
  have h' : 0 ≤ flow sol T f (min t T) ω :=
    closure_minimal hi hc (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
  rwa [min_eq_left ht] at h'

end Mean
end Theory05.Walsh.Shift
