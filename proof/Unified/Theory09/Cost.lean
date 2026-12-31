import Unified.Theory09.Expect
import Unified.Theory09.Residual
import Unified.BridgeField
import Unified.MildRestart
import Unified.MildStableRisk

open MeasureTheory Filter Set Unified.Stable SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Index} {D : MarkedPRM ι P F}
    {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- For the actual stable intensity the L² + L¹ decomposition follows
from a single integrated cost bound. -/
theorem cost_centered [F.IsComplete P] (hi : Compensated D g I)
    (hc : (∫⁻ z, Stable.cost (g z) ∂P.prod (intensity ι)) < ∞) (t : ℝ≥0) :
    Integrable (I t) P ∧ (∫ ω, I t ω ∂P) = 0 := by
  let E := {z : Ω × Point | ‖g z‖ₑ ^ 2 ≤ ‖g z‖ₑ}
  have h := hi.predictable
  have he : MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E} := by
    unfold MarkedPredictable at h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurableSet_le (h.eNorm.pow_const 2) h.eNorm
  have hf : MarkedPredictable F (E.indicator g) := Measurable.indicator h he
  have hv : MarkedPredictable F (Eᶜ.indicator g) := Measurable.indicator h he.compl
  have hf2 : MemLp (E.indicator g) 2 (P.prod (intensity ι)) := by
    rw [memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable]
    refine ⟨(hf.measurable.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
      (lt_of_le_of_lt (lintegral_mono ?_) hc)⟩
    intro z
    dsimp only
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,Stable.cost,min_eq_left hz]
      simp only [Real.eNorm_eq_ofReal_abs,abs_pow,ENNReal.ofReal_pow (abs_nonneg _),le_refl]
    · simp [hz]
  have hv1 : Integrable (Eᶜ.indicator g) (P.prod (intensity ι)) := by
    refine ⟨hv.measurable.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
      (lt_of_le_of_lt (lintegral_mono ?_) hc)⟩
    intro z
    dsimp only
    by_cases hz : z ∈ E
    · simp [hz]
    · rw [indicator_of_mem (mem_compl hz),Stable.cost,min_eq_right (le_of_not_ge hz)]
  refine compensated_mean D hf hv hf2 hv1 ?_ t
  have heq : (fun ω p => E.indicator g (ω,p) + Eᶜ.indicator g (ω,p)) = fun ω p => g (ω,p) := by
    funext ω p
    by_cases hp : (ω,p) ∈ E <;> simp [hp]
  rw [heq]
  exact hi.isIntegral

theorem stopped_compensated_mean [F.IsComplete P] [F.IsRightContinuous]
    (hi : Compensated D g I) (θ : Ω → ℝ≥0)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (hc : (∫⁻ ω, spent ι g ω (θ ω) ∂P) < ∞) (t : ℝ≥0) :
    Integrable (fun ω => I (min (θ ω) t) ω) P ∧ (∫ ω, I (min (θ ω) t) ω ∂P) = 0 := by
  have hj := hi.sub (hi.after_stop hθ)
  have hm : Measurable (fun z => Stable.cost ((g - (later θ).indicator g) z)) := cost_cont.measurable.comp hj.predictable.measurable
  have hb : (∫⁻ z, Stable.cost ((g - (later θ).indicator g) z) ∂P.prod (intensity ι)) < ∞ := by
    rw [lintegral_prod _ hm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hc
    rw [spent,← lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
    apply lintegral_congr
    intro p
    by_cases h : θ ω < p.1
    · simp [later,h,h.not_ge]
    · simp [later,h,le_of_not_gt h]
  have he : (I - (fun s ω => I s ω - I (min (θ ω) s) ω)) t = (fun ω => I (min (θ ω) t) ω) := by
    funext ω
    simp
  rw [← he]
  exact cost_centered hj hb t

omit m in
theorem pathEnergy_le {H : ℝ≥0 → Ω → ℝ → ℝ} (ω : Ω) {n : ℕ} {r : ℝ≥0}
    (hr : (r : WithTop ℝ≥0) ≤ energyStop H n ω) :
    pathEnergy H r ω ≤ n := by
  refine le_trans ?_ (stopped_pathEnergy_le H n ω)
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (Ioc (0:ℝ) r) _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans hr
  simp only [spatialEnergy,zeroExtendField,ite_eq_left hs.1.le,stopField,
    ite_eq_left (And.intro (Real.toNNReal_pos.mpr hs.1) he),le_refl]

end Unified.Theory09
