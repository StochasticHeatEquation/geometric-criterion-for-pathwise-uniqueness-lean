import Unified.Local16.Bias
import Unified.StopGrid
import Unified.StopPartition
import Unified.TailTransfer

/-! Optional projection on the event that a selected point has arrived.
The time is only specified on this event. A grid point above the terminal
time uses the terminal likelihood itself. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Bias

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {τ : Ω → ℝ≥0} {G : Set Ω}

theorem sample (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hi : (∫⁻ ω, peak (size Z) T ω ∂P) < ∞)
    (ht : ∀ ω ∈ G, τ ω ≤ T)
    (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t})) :
    AEMeasurable (G.indicator (fun ω => ENNReal.ofReal (Z (τ ω) ω))) P ∧
    law P Z T G = ∫⁻ ω in G, ENNReal.ofReal (Z (τ ω) ω) ∂P := by
  obtain ⟨d,hd,hle,hlim,he⟩ := grid_exists_of_event hG
  have hg : MeasurableSet G := by
    rw [← inter_eq_self_of_subset_left (show G ⊆ {ω | τ ω ≤ T} from ht)]
    exact F.le _ _ (hG T)
  let Y := fun t ω => ENNReal.ofReal (Z (min t T) ω)
  have hY (t) : Measurable (Y t) :=
    ((hm.1 _).measurable.mono (F.le _) le_rfl).ennreal_ofReal
  have hv (n) : law P Z T G = ∫⁻ ω in G, Y (d n ω) ω ∂P := by
    rw [law,withDensity_apply _ hg,
      partition_integral (P := P) (hd n) (he n) (fun _ ω => ENNReal.ofReal (Z T ω)),
      partition_integral (hd n) (he n) Y]
    refine tsum_congr fun t => ?_
    unfold Y
    rcases le_total t.val T with h|h
    · rw [min_eq_left h,
        ← ofReal_integral_eq_lintegral_ofReal (hm.integrable T).integrableOn
          (ae_restrict_of_ae (hn.mono fun _ h => h T)),
        ← ofReal_integral_eq_lintegral_ofReal (hm.integrable t.val).integrableOn
          (ae_restrict_of_ae (hn.mono fun _ h => h t.val)),hm.setIntegral_eq h (he n _)]
    · rw [min_eq_right h]
  let W := fun n => G.indicator (fun ω => Y (d n ω) ω)
  have hw (n) : Measurable (W n) := partition_meas (hd n) hg (he n) hY
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop
      (𝓝 (G.indicator (fun v => ENNReal.ofReal (Z (τ v) v)) ω)) := by
    filter_upwards [hc] with ω hc'
    by_cases h : ω ∈ G
    · have hv' : Tendsto (fun n => min (d n ω) T) atTop (𝓝[≥] τ ω) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => le_min
          (hle n ω) (ht ω h)⟩
        simpa only [min_eq_left (ht ω h)] using (hlim ω).min (tendsto_const_nhds (x := T))
      simp only [W,indicator_of_mem h]
      exact ENNReal.tendsto_ofReal
        ((continuousWithinAt_Ioi_iff_Ici.mp (hc'.isRightContinuous _)).tendsto.comp hv')
    · simp [W,h]
  refine ⟨ENNReal.aemeasurable_of_tendsto (fun n => (hw n).aemeasurable) hl,?_⟩
  have hu : Tendsto (fun n => ∫⁻ ω, W n ω ∂P) atTop
      (𝓝 (∫⁻ ω, G.indicator (fun v => ENNReal.ofReal (Z (τ v) v)) ω ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (peak (size Z) T) hw ?_ hi.ne hl
    · intro n
      refine ae_of_all _ fun ω => ?_
      by_cases h : ω ∈ G
      · unfold W
        rw [indicator_of_mem h]
        refine le_iSup_of_le (min (d n ω) T) (le_iSup_of_le (min_le_right ..) ?_)
        rw [size,Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      · simp [W,h]
  rw [lintegral_indicator hg] at hu
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hu ?_
  filter_upwards with n
  unfold W
  rw [lintegral_indicator hg]
  exact hv n

end Unified.Local16.Bias
