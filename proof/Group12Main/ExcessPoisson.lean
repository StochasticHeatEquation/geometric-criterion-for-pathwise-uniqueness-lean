import Unified.Local16.UniformClockRootPaths
import Unified.ResolvePoissonTilt
import Unified.MildIdentities
/- A deterministic-start backward tilt for the actual weak operator.
   The price field need not represent the state. The arguments follow
   MildIdentities, ResolveChargeWhite, ResolveWalsh, ResolvePoissonFlow
   and ResolvePoissonTilt with the driver unchanged. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Resolve Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group12.ExcessTilt
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
    {γ : ℝ} {W : WhiteNoise P F} {e : Stable.Index} {D : Stable.MarkedPRM e P F}
    {I : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} {r : ℝ} {f : Probe}

open Unified.Stable Unified.Gaussian
theorem jump_terminal (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ I, Compensated D (timeMarkField γ u (backward T T f)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  have he := op.terminal hc hi₀ f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem rootMark_terminal (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (f : Probe) (hT : (T:ℝ) < r) :
    ∃ I, Compensated D (flowMark γ u f r T) I ∧
      ∀ᵐ ω ∂P, Gaussian.pair (X T ω) (f.flow (r-T)).f = Gaussian.pair μ (f.flow r).f +
        I T ω := by
  obtain ⟨I,hi,he⟩ := jump_terminal h hc hi₀ T _ (f.flow (r-T)).int
  rw [f.flow_backward hT] at hi
  simp_rw [f.flow_heat hT] at he
  exact ⟨I,hi,he⟩

theorem rootMark_pair (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, Gaussian.pair (X t ω) (f.flow (r-t)).f = Gaussian.pair μ (f.flow r).f +
      I t ω := by
  obtain ⟨J,hj,he⟩ := rootMark_terminal h hc hi₀ f ((NNReal.coe_le_coe.mpr ht).trans_lt hT)
  have hk := hi.sub (hi.after t)
  rw [flowMark_cut γ u f r ht] at hk
  filter_upwards [he,hj.unique hk] with ω hw hx
  simpa only [hx t,Pi.sub_apply,min_self,sub_self,sub_zero] using hw

theorem rootMark_pos (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ Gaussian.pair μ (f.flow r).f + I t ω := by
  let d := fun _ : Ω => Gaussian.pair μ (f.flow r).f
  let J := D.integral hi.localCost hi.predictable
  have he := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  have hp (s : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ d ω + J (min s T) ω := by
    filter_upwards [rootMark_pair h hc hi₀ hT hi (min_le_right s T),he] with ω hw hj
    change 0 ≤ Gaussian.pair μ (f.flow r).f + D.integral _ _ _ _
    rw [← hj,← hw]
    exact (f.flow _).pair_nonneg _
  filter_upwards [he,hp T,ae_all_iff.mpr (fun n => hp (denseSeq ℝ≥0 n))] with ω hw hω hn t ht
  change 0 ≤ d ω + I t ω
  rw [hw t]
  change 0 ≤ d ω + J t ω
  rcases ht.eq_or_lt with ht|ht
  · simpa [ht] using hω
  by_contra! hlt
  have hc : ContinuousWithinAt (fun s => d ω + J s ω) (Ioi t) t :=
    continuousWithinAt_const.add ((D.integral_cadlag hi.localCost hi.predictable ω).isRightContinuous t)
  have hl : ∀ᶠ s in 𝓝[>] t, d ω + J s ω < 0 := hc.eventually (gt_mem_nhds hlt)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  obtain ⟨_,⟨i,rfl⟩,hl',hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between
    (lt_min (show t < b from hb) ht)
  have hx := hn i
  rw [min_eq_left (lt_min_iff.mp hu).2.le] at hx
  exact (not_lt.mpr hx) (hb' ⟨hl',(lt_min_iff.mp hu).1⟩)

theorem rootMark_bound (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Laplace.weight e (flowMark γ u f r T) I
      (fun ω => Gaussian.pair μ (f.flow r).f) t ω ≤ 1 := by
  filter_upwards [rootMark_pos h hc hi₀ hT hi] with ω hw t ht
  rw [Laplace.weight,Real.exp_le_one_iff]
  have hp : 0 ≤ Laplace.area e (flowMark γ u f r T) t ω :=
    integral_nonneg fun _ => Laplace.psi_nonneg _
  linarith [hw t ht]

theorem rootMark_weight (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (hT : (T:ℝ) < r)
    (hi : Compensated D (flowMark γ u f r T) I) (ht : t ≤ T) :
    tilt X u e.val (e.val*γ) f r t =ᵐ[P] Laplace.weight e (flowMark γ u f r T) I
      (fun ω => Gaussian.pair μ (f.flow r).f) t := by
  filter_upwards [rootMark_pair h hc hi₀ hT hi ht,flowMark_area hi ht] with ω hw he
  rw [tilt,Probe.test,hw,Laplace.weight,← Real.exp_add,he,charge_eq]
  congr 1
  ring

theorem root_jump_tilt (h : Stable.RootInput D γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) :
    Resolve.TiltEquation P F X u e.val (e.val * γ) := by
  intro f r s t hst ht A hA
  obtain ⟨I,hi,_⟩ := rootMark_terminal h hc hi₀ f ht
  have hd : Measurable[F 0] (fun ω => Gaussian.pair μ (f.flow r).f) :=
    measurable_const
  have hd0 : ∀ᵐ ω ∂P, 0 ≤ Gaussian.pair μ (f.flow r).f :=
    ae_of_all _ fun _ => (f.flow r).pair_nonneg _
  refine (integral_congr_ae (ae_restrict_of_ae (rootMark_weight h hc hi₀ ht hi le_rfl))).trans ?_
  exact (hi.weight_event (flowMark_nonneg γ u f r t) hd hd0 (rootMark_bound h hc hi₀ ht hi)
    hst le_rfl hA).trans (integral_congr_ae (ae_restrict_of_ae (rootMark_weight h hc hi₀ ht hi hst).symm))

end SHEUnified.Group12.ExcessTilt
end
#check @SHEUnified.Group12.ExcessTilt.root_jump_tilt
#print axioms SHEUnified.Group12.ExcessTilt.root_jump_tilt
