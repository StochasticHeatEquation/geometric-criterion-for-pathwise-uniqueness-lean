import DotLocalizedHeat
import Unified.Local16.RegBoundsActual

/-! The positive-time first moment is obtained from the accepted regularized bounds. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Unified.Gaussian RegularizedBounds
open Unified.HeatStart (evolve)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : State} {u : Paths.Field Ω}

omit [IsProbabilityMeasure P] in
theorem actual_mean (h : Heat P F μ X u) {s : ℝ≥0} (hs : 0 < s) (hm : Measurable (X s)) :
    Integrable (fun ω => avg 2 (X s ω)) P ∧
    (∫ ω, avg 2 (X s ω) ∂P) = avg (2+(s:ℝ)) μ := by
  have ht := NNReal.coe_pos.mpr hs
  have ht2 : (0:ℝ) < 2 := by norm_num
  have hi : Integrable (fun ω => ((X s ω).mass:ℝ)) P := h.martingale.integrable s
  have hn (x : ℝ) : ‖heatKernel 2 x‖ ≤ heatKernel 2 0 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero ht2 x
  have h2 : Integrable (fun ω => avg 2 (X s ω)) P := by
    refine (hi.mul_const (heatKernel 2 0)).mono'
      ((avg_meas ht2).comp hm).aestronglyMeasurable ?_
    filter_upwards with ω
    have ha := integral_mono (avg_int ht2 (X s ω)) (integrable_const (heatKernel 2 0))
      (heatKernel_le_at_zero ht2)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ avg 2 (X s ω) from
      integral_nonneg (heatKernel_nonneg _))]
    simp only [integral_const,smul_eq_mul,Measure.real,← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal] at ha
    exact ha
  refine ⟨h2,?_⟩
  have me : Measurable (evolve μ s) := by
    have hk : Measurable (fun p : ℝ × ℝ => heatKernel s (p.1-p.2)) :=
      (continuous_heatKernel ht).measurable.comp (measurable_fst.sub measurable_snd)
    exact (hk.stronglyMeasurable.integral_prod_right' (ν:=μ.toMeasure)).measurable
  have hv := mean_integral hm (continuous_heatKernel ht2).measurable
    (heatKernel_nonneg 2) hn (P:=P) h2
  rw [meanMeasure,h.mean,heatMeasure,ite_eq_right hs.ne',
    integral_withDensity_eq_integral_toReal_smul me.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hv
  have he := HeatStart.semigroup μ ht2 ht 0
  simp only [HeatStart.evolve,zero_sub,heatKernel_neg] at he
  refine hv.symm.trans ?_
  simp only [ENNReal.toReal_ofReal (HeatStart.nonneg _ _ _),smul_eq_mul]
  unfold avg
  simpa only [HeatStart.evolve,mul_comm] using he

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

def MeanHeat (ρ : Measure E) (f : Reader E) : Prop :=
  ∀ μ : State, ∀ s : ℝ≥0, 0 < s →
    Integrable (fun w => ((states f (μ,μ) s w).1.mass:ℝ)) ρ ∧
    Integrable (fun w => avg 2 (states f (μ,μ) s w).1) ρ ∧
    (∫ w, avg 2 (states f (μ,μ) s w).1 ∂ρ) = avg (2+(s:ℝ)) μ

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] in
theorem transport_mean {input : Ω → E} (hp : MeasurePreserving input P ρ)
    (hf : Measurable f)
    (h : ∀ μ, ∃ u : Paths.Field Ω,
      Heat P F μ (track (onInput f μ input)) u) : MeanHeat ρ f := by
  intro μ s hs
  obtain ⟨v,hx⟩ := h μ
  have hm := (states_meas hf (μ,μ) s).fst
  have hg := (avg_meas (by norm_num : (0:ℝ) < 2)).comp hm
  obtain ⟨hi,he⟩ := actual_mean hx hs (hm.comp hp.measurable)
  have mm : Measurable (fun w => ((states f (μ,μ) s w).1.mass:ℝ)) :=
    measurable_coe_nnreal_real.comp (FiniteMeasure.continuous_mass.measurable.comp hm)
  rw [← hp.map_eq]
  exact ⟨(integrable_map_measure mm.aestronglyMeasurable hp.measurable.aemeasurable).mpr
      (hx.martingale.integrable s),
    (integrable_map_measure hg.aestronglyMeasurable hp.measurable.aemeasurable).mpr hi,
    (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).trans he⟩

end DotIntegrals.Localized
end
