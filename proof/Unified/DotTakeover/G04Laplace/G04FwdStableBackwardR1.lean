import Unified.DotTakeover.G04Laplace.G04FwdStableScalarR1
import Unified.MildDual
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable Unified.Mild
open Unified.Local16
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Forward

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ R : ℝ}
    {T s t : ℝ≥0} {B : Set Ω} [F.IsComplete P] [F.IsRightContinuous]

def stableBackwardAmplitude (u : Paths.Field Ω) (γ R : ℝ) (T : ℝ≥0)
    (f : ℝ →ᵇ ℝ) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  backward T R f (s,y) * (u s ω y:ℝ)^γ

theorem heat_nn (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (r x : ℝ) :
    0 ≤ heat f r x := integral_nonneg fun _ => hf _

theorem backward_amplitude_nn {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ ω s y, 0 ≤ stableBackwardAmplitude u γ R T f ω s y := by
  intro ω s y
  unfold stableBackwardAmplitude backward onTime
  apply mul_nonneg _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  by_cases hs : s ∈ Ioc 0 T
  · simp only [indicator_of_mem hs]
    exact heat_nn f hf _ _
  · simp only [indicator_of_notMem hs,le_refl]

/-- The actual original stable backward heat test is one compensated integral,
simultaneously valid at all fixed times and bounded below on whole paths.
Only integrable bounded continuous nonnegative deterministic test data are used. -/
theorem stable_backward_trace (h : Stable.LocalWeakSolution D γ μ X u)
    (hR : (T:ℝ) < R) (f : ℝ →ᵇ ℝ) (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x) :
    ∃ I, Compensated D (driver (stableBackwardAmplitude u γ R T f)) I ∧
      (∀ s, s ≤ T → ∀ᵐ ω ∂P, Gaussian.pair (X s ω) (heat f (R-s)) =
        Gaussian.pair μ (heat f R) + I s ω) ∧
      (∀ᵐ ω ∂P, ∀ s, -I s ω ≤ Gaussian.pair μ (heat f R)) := by
  obtain ⟨J,op,ho⟩ := h.operator T
  obtain ⟨J₀,hJ₀,_⟩ := ho _ (backward_good T R f)
  obtain ⟨I,hI,had,hme,hcad⟩ := (D.exists_compensated_iff hJ₀.predictable).mpr hJ₀.localCost
  have hdriver : driver (stableBackwardAmplitude u γ R T f) = timeMarkField γ u (backward T R f) := rfl
  rw [← hdriver] at hI
  have hstop (s : ℝ≥0) (hs : s ≤ T) :
      Compensated D (timeMarkField γ u (backward s R f)) (fun t => I (min s t)) := by
    have hcut := SHEClosed.Actual.stop_jump hI s
    have eq : (fun z : Ω × Point => if z.2.1 ≤ s then driver (stableBackwardAmplitude u γ R T f) z else 0) =
      timeMarkField γ u (backward s R f) := by
      funext p
      by_cases hp : p.2.1 ≤ s
      · simp [driver,stableBackwardAmplitude,timeMarkField,backward,onTime,indicator,hp,hp.trans hs]
      · simp [driver,stableBackwardAmplitude,timeMarkField,backward,onTime,indicator,hp]
    rw [eq] at hcut
    exact hcut
  have hfixed (s : ℝ≥0) (hs : s ≤ T) : ∀ᵐ ω ∂P,
      Gaussian.pair (X s ω) (heat f (R-s)) = Gaussian.pair μ (heat f R) + I s ω := by
    obtain ⟨J,op,ho⟩ := h.operator s
    obtain ⟨I',hI',he⟩ := ho _ (backward_good s R f)
    have hsR := (NNReal.coe_le_coe.mpr hs).trans_lt hR
    filter_upwards [op.smoothed_average h.paths.cadlag h.paths.initial hsR f hf,
      he,hI'.unique (hstop s hs)] with ω hω hJ hu
    rw [hω,hJ,hu s,min_self]
  have hFreeze : ∀ᵐ ω ∂P, ∀ t, I t ω = I (min T t) ω := by
    have hT := hstop T le_rfl
    rw [← hdriver] at hT
    exact hI.unique hT
  have hbf (t : ℝ≥0) : ∀ᵐ ω ∂P, -I t ω ≤ Gaussian.pair μ (heat f R) := by
    filter_upwards [hfixed (min T t) (min_le_left _ _),hFreeze] with ω hw hT
    rw [hT t]
    have hnn : 0 ≤ Gaussian.pair (X (min T t) ω) (heat f (R-(min T t:ℝ≥0))) :=
      integral_nonneg fun x => heat_nn f hfn _ _
    linarith
  refine ⟨I,hI,hfixed,?_⟩
  filter_upwards [ae_all_iff.mpr fun n => hbf (TopologicalSpace.denseSeq ℝ≥0 n)] with ω hw t
  refine (isClosed_Iic : IsClosed (Iic (Gaussian.pair μ (heat f R)))).mem_of_frequently_of_tendsto ?_
    ((hcad ω).isRightContinuous t).neg
  intro he
  obtain ⟨d,htd,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr htd)
  exact hd hn (hw n)

/-- Original stable forward-time generator for a smoothened backward heat
test. The generator integral is obtained from the original marked noise and
not asserted as an additional condition. -/
theorem stable_backward_generator (h : Stable.LocalWeakSolution D γ μ X u)
    (hR : (T:ℝ) < R) (f : ℝ →ᵇ ℝ) (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let rate := powerRate a (stableBackwardAmplitude u γ R T f)
    let Y := fun r ω => ENNReal.ofReal (Real.exp (-(Gaussian.pair (X r ω) (heat f (R-r)))))
    (∫⁻ ω in B, Y t ω ∂P) = (∫⁻ ω in B, Y s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, Y r ω * ENNReal.ofReal ((rate (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro rate Y
  obtain ⟨I,hi,hEq,hbound⟩ := stable_backward_trace h hR f hf hfn
  let A := Gaussian.pair μ (heat f R)
  let V := fun r ω => ENNReal.ofReal (Real.exp (-(A+I r ω)))
  have he (r) (hr : r ≤ T) : Y r =ᵐ[P] V r := by
    filter_upwards [hEq r hr] with ω hw
    simp only [Y,V,A,hw]
  have hg := stable_scalar_generator hi (backward_amplitude_nn hfn) hbound hst hB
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
#print axioms G04.Dual.Forward.stable_backward_trace
#print axioms G04.Dual.Forward.stable_backward_generator
