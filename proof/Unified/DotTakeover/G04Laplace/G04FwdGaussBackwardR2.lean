import Unified.DotTakeover.G04Laplace.G04FwdGaussScalarR2
import Unified.DotTakeover.G04Laplace.G04GaussTailR4
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Mild Unified.Local16 Theory05.Walsh
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Forward

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ R : ℝ} {T s t : ℝ≥0} {B : Set Ω}

/-- Actual original Gaussian backward heat trace, on one native Walsh
integral over the whole time window, including its frozen terminal prefix. -/
theorem gaussian_backward_trace (h : Gaussian.WeakSolution W γ μ X u)
    (hR : (T:ℝ) < R) (f : ℝ →ᵇ ℝ) (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x) :
    let G := Gaussian.integrand γ u (backward T R f)
    ∃ (p : PredictableField F G) (l : LocallySquareIntegrable P G),
      (∀ s, s ≤ T → ∀ᵐ ω ∂P, Gaussian.pair (X s ω) (Mild.heat f (R-s)) =
        Gaussian.pair μ (Mild.heat f R) + Real.sqrt 2*localIntegral W p l s ω) ∧
      (∀ᵐ ω ∂P, ∀ s, -(Real.sqrt 2*localIntegral W p l s ω) ≤ Gaussian.pair μ (Mild.heat f R)) := by
  intro G
  obtain ⟨J,op,ho⟩ := h.operator T
  obtain ⟨p,l,he⟩ := ho _ (backward_good T R f)
  have hfixed (s : ℝ≥0) (hs : s ≤ T) : ∀ᵐ ω ∂P,
      Gaussian.pair (X s ω) (Mild.heat f (R-s)) = Gaussian.pair μ (Mild.heat f R) +
        Real.sqrt 2*localIntegral W p l s ω := by
    obtain ⟨J,op,ho⟩ := h.operator s
    obtain ⟨ps,ls,hes⟩ := ho _ (backward_good s R f)
    have hsR := (NNReal.coe_le_coe.mpr hs).trans_lt hR
    have hl := SHEClosed.Actual.white_local W ps p ls l (isStoppingTime_const F s) (by
      intro r ω y hr hrs
      have hrs' : r ≤ s := WithTop.coe_le_coe.mp hrs
      simp [Gaussian.integrand,backward,onTime,indicator,hr,hrs',hrs'.trans hs]) s
    filter_upwards [op.smoothed_average h.paths.cadlag h.paths.initial hsR f hf,hes,hl] with ω hw hJ hi
    rw [hw,hJ,hi le_rfl]
  have hz : ∀ s ω y, T < s → G s ω y = 0 := by
    intro s ω y hs
    simp [G,Gaussian.integrand,backward,onTime,indicator,not_le.mpr hs]
  have hbf (t : ℝ≥0) : ∀ᵐ ω ∂P, -(Real.sqrt 2*localIntegral W p l t ω) ≤ Gaussian.pair μ (Mild.heat f R) := by
    filter_upwards [hfixed (min T t) (min_le_left _ _),SHEClosed.Actual.local_walsh_prefix_end W p l hz t]
      with ω hw hT
    rw [hT]
    have hnn : 0 ≤ Gaussian.pair (X (min T t) ω) (Mild.heat f (R-(min T t:ℝ≥0))) :=
      integral_nonneg fun x => heat_nn f hfn _ _
    linarith
  refine ⟨p,l,hfixed,?_⟩
  filter_upwards [ae_all_iff.mpr fun n => hbf (denseSeq ℝ≥0 n)] with ω hw t
  have hc : Continuous (fun s => -(Real.sqrt 2*localIntegral W p l s ω)) :=
    (continuous_const.mul ((localIntegral_spec W p l).1.1 ω)).neg
  refine (isClosed_Iic : IsClosed (Iic (Gaussian.pair μ (Mild.heat f R)))).mem_of_frequently_of_tendsto ?_
    (hc.continuousAt.continuousWithinAt (s:=Ioi t))
  intro he
  obtain ⟨d,htd,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr htd)
  exact hd hn (hw n)

/-- Actual Gaussian forward backward-heat generator, derived from its
native weak solution and not from a supplied duality identity. -/
theorem gaussian_backward_generator (h : Gaussian.WeakSolution W γ μ X u)
    (hR : (T:ℝ) < R) (f : ℝ →ᵇ ℝ) (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let rate := gaussianRate (Gaussian.integrand γ u (backward T R f))
    let Y := fun r ω => ENNReal.ofReal (Real.exp (-(Gaussian.pair (X r ω) (Mild.heat f (R-r)))))
    (∫⁻ ω in B, Y t ω ∂P) = (∫⁻ ω in B, Y s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, Y r ω * ENNReal.ofReal ((rate (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro rate Y
  obtain ⟨p,l,hEq,hbound⟩ := gaussian_backward_trace h hR f hf hfn
  let A := Gaussian.pair μ (Mild.heat f R)
  let V := fun r ω => ENNReal.ofReal (Real.exp (-(A+Real.sqrt 2*localIntegral W p l r ω)))
  have he (r) (hr : r ≤ T) : Y r =ᵐ[P] V r := by
    filter_upwards [hEq r hr] with ω hw
    simp only [Y,V,A,hw]
  have hg := gaussian_scalar_generator W p l hbound hst ht hB
  calc
    _ = ∫⁻ ω in B, V t ω ∂P := lintegral_congr_ae (ae_restrict_of_ae (he t ht))
    _ = (∫⁻ ω in B, V s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, V r ω * ENNReal.ofReal ((rate (r,ω)).toReal)
        ∂P ∂timeMeasure := hg
    _ = _ := by
      rw [lintegral_congr_ae (ae_restrict_of_ae (he s (hst.trans ht)).symm)]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (he r (hr.2.trans ht))] with ω hw
      rw [hw]

end G04.Dual.Forward
#print axioms G04.Dual.Forward.gaussian_backward_trace
#print axioms G04.Dual.Forward.gaussian_backward_generator
