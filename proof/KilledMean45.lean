import KilledRegular45

/-! The stopped and the original mass have right-continuous means.
In fact the convergence at each deterministic time takes place in L¹.
The dominating variable below is the mass at that time. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open Unified.Stable (Index MarkedPRM Compensated)
open RegularizedBounds (mass)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T t s : ℝ≥0} {A : Calendar45} {R : Noise45 Ω}
    {X : ℝ≥0 → Ω → FiniteMeasure ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {a : Index} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {c u v : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ}

variable {Y : ℝ≥0 → Ω → ℝ}

theorem mass_L1_45 (g : Supermartingale Y F P)
    (hn : ∀ ω s, 0 ≤ Y s ω) (hc : ∀ ω, IsCadlag (fun s => Y s ω)) (s : ℝ≥0) :
    Tendsto (fun r => ∫ ω, ‖Y r ω - Y s ω‖ ∂P) (𝓝[>] s) (𝓝 0) ∧
      ContinuousWithinAt (fun r => ∫ ω, Y r ω ∂P) (Ioi s) s := by
  let f := fun r ω => min (Y s ω) (Y r ω)
  have hi (r) : Integrable (f r) P := by
    refine (g.integrable s).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (((g.integrable s).aemeasurable.min (g.integrable r).aemeasurable)).aestronglyMeasurable
    change ‖min (Y s ω) (Y r ω)‖ ≤ _
    rw [Real.norm_of_nonneg (le_min (hn ω s) (hn ω r))]
    exact min_le_left _ _
  have hmin : Tendsto (fun r => ∫ ω, f r ω ∂P) (𝓝[>] s) (𝓝 (∫ ω, Y s ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (Y s)
      (Eventually.of_forall fun r => (hi r).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun ω => ?_) (g.integrable s)
      (ae_of_all _ fun ω => ?_)
    · change ‖min (Y s ω) (Y r ω)‖ ≤ _
      rw [Real.norm_of_nonneg (le_min (hn ω s) (hn ω r))]
      exact min_le_left _ _
    have h := (hc ω).isRightContinuous s
    simpa only [min_self] using
      (tendsto_const_nhds (x := Y s ω)).min h.tendsto
  have hle (r : ℝ≥0) (hr : s ≤ r) :
      (∫ ω, Y r ω ∂P) ≤ ∫ ω, Y s ω ∂P := by
    simpa only [setIntegral_univ] using g.setIntegral_le hr MeasurableSet.univ
  have he : Tendsto (fun r => ∫ ω, Y r ω ∂P) (𝓝[>] s) (𝓝 (∫ ω, Y s ω ∂P)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin tendsto_const_nhds
      (Eventually.of_forall fun r => integral_mono (hi r) (g.integrable r)
        (fun ω => min_le_right _ _)) ?_
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact hle r (show s < r from hr).le
  refine ⟨?_,he⟩
  have a (r) : (∫ ω, ‖Y r ω - Y s ω‖ ∂P) =
      (∫ ω, Y r ω ∂P) + (∫ ω, Y s ω ∂P) - ((∫ ω, f r ω ∂P) + ∫ ω, f r ω ∂P) := by
    rw [← integral_add (g.integrable r) (g.integrable s),
      ← integral_add (hi r) (hi r),
      ← integral_sub (f := fun ω => Y r ω + Y s ω) (g := fun ω => f r ω + f r ω)
        ((g.integrable r).add (g.integrable s)) ((hi r).add (hi r))]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Real.norm_eq_abs,f]
    rcases le_total (Y s ω) (Y r ω) with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l),min_eq_left l]
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr l),min_eq_right l]
    ring
  simp_rw [a]
  simpa only [sub_self] using (he.add (tendsto_const_nhds (x := ∫ ω, Y s ω ∂P))).sub
    (hmin.add hmin)

theorem Regular45.mean_right (g : Regular45 P F A R T c u ξ X) (s : ℝ≥0) :
    Tendsto (fun r => ∫ ω, ‖stoppedMass45 X T r ω - stoppedMass45 X T s ω‖ ∂P)
      (𝓝[>] s) (𝓝 0) ∧
    ContinuousWithinAt (fun r => ∫ ω, stoppedMass45 X T r ω ∂P) (Ioi s) s := by
  have h := mass_L1_45 g.massVersionSuper g.nonneg g.cadlag s
  have e (r) : stoppedMass45 X T r =ᵐ[P] regular45 X T r := by
    by_cases hr : r ≤ T
    · simpa only [stoppedMass45,min_eq_left hr] using g.version r hr
    have ht := le_of_not_ge hr
    filter_upwards [Grid45.clean_limit g.massSuper (stopped_nonneg45 X T)] with ω hw
    refine tendsto_nhds_unique ?_ (hw r)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    simp only [stoppedMass45,min_eq_right ht,
      min_eq_right (ht.trans (show r < q from hq.2).le)]
  have eq (r) : (∫ ω, stoppedMass45 X T r ω ∂P) = ∫ ω, regular45 X T r ω ∂P :=
    integral_congr_ae (e r)
  simp_rw [eq]
  refine ⟨h.1.congr' (Eventually.of_forall fun r => integral_congr_ae ?_),h.2⟩
  filter_upwards [e r,e s] with ω er es
  rw [er,es]

end Unified.Theory10.Window
