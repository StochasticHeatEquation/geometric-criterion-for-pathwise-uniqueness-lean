import Unified.Local18.FarLaw

/-! Undo the near change of density, with the zero reading excluded. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def nearTerm (X : Paths.Process Ω) (u : Paths.Field Ω) (a b R d j C : ℝ)
    (g : HeatGrid) (n : ℕ) (z : Ω × ℝ × ℝ) :=
  nearWeight X a b R d j C g n z * ENNReal.ofReal (nearField X u a b R n z)

omit [IsProbabilityMeasure P] in
theorem near_expand (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hu : Paths.PredictableField F.predictable u)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (nearField X u a b R n z) ∂nearLaw P X a b R d j C g n) =
      ∫⁻ ω in lives X a b R d j C g n, ∫⁻ s in Ioc 0 (stepTime n/2),
        ∫⁻ y, nearTerm X u a b R d j C g n (ω,s,y) ∂volume ∂volume ∂P := by
  have mw := near_weight_meas ad hc a b R d j C g n
  have h := localHeat_meas ad hc a b R n (lives X a b R d j C g n)
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have mv : Measurable (fun z : Ω × ℝ × ℝ =>
      (u (1-stepTime n+z.2.1).toNNReal z.1 z.2.2 : ℝ)) := by
    apply NNReal.continuous_coe.measurable.comp
    exact hm.comp (((measurable_real_toNNReal.comp (measurable_const.add
      (measurable_fst.comp measurable_snd))).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  have mf : AEMeasurable (nearField X u a b R n)
      (nearBase (P.restrict (lives X a b R d j C g n)) n) :=
    (measurable_const.mul mv).aemeasurable.div h
  rw [nearLaw,lintegral_withDensity_eq_lintegral_mul₀ mw mf.ennreal_ofReal]
  exact base_expand (AEMeasurable.mul mw mf.ennreal_ofReal)

omit m in
theorem near_restore (u : Paths.Field Ω) {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ}
    {ω : Ω} {s y : ℝ} (hr : 4 ≤ R) (h : ω ∈ cut X a b R d j C g n s.toNNReal)
    (hh : backwardWindow X a b R n s.toNNReal ω ∈ Ioc 0 (barrier d j C n))
    (hy : y ∈ nearWindow a b R n) :
    nearTerm X u a b R d j C g n (ω,s,y) = (u (1-stepTime n+s).toNNReal ω y : ℝ≥0∞) := by
  have hp := nearLength_pos hr
  have hx := hh.1
  simp only [nearTerm,nearWeight,localHeat,h,hy,hh,and_self,ite_true,nearField]
  rw [← ENNReal.ofReal_mul (div_nonneg hx.le hp.le),← ENNReal.ofReal_coe_nnreal]
  congr 1
  field_simp

omit m in
theorem near_term_meas {a b R d j C : ℝ} {g : HeatGrid} {n : ℕ}
    {ω : Ω} {s : ℝ} (hr : 4 ≤ R) (h : ω ∈ cut X a b R d j C g n s.toNNReal)
    (hh : backwardWindow X a b R n s.toNNReal ω ∈ Ioc 0 (barrier d j C n))
    (hv : Measurable (u (1-stepTime n+s).toNNReal ω)) :
    Measurable (fun y => nearTerm X u a b R d j C g n (ω,s,y)) := by
  convert hv.coe_nnreal_ennreal.indicator
    (show MeasurableSet (nearWindow a b R n) from measurableSet_Ioo) using 1
  funext y
  by_cases hy : y ∈ nearWindow a b R n
  · rw [near_restore u hr h hh hy,indicator_of_mem hy]
  simp [nearTerm,nearWeight,hy]

end Unified.Local18
