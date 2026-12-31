import Unified.Local16.BackTest
import Unified.LipDriver
import Unified.MildDual

/-! Conditional heat mean under the original law, on every event in the
original filtration. The two observations use a single true martingale. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
  Unified.Stable Unified.Couple Unified.Mild Unified.Gaussian
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0} {f : ℝ →ᵇ ℝ}
  [F.IsComplete P] [F.IsRightContinuous]

theorem heat_mean (ha : MeasurableSet A) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u)
    (hst : s < T) (hf : Integrable f) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    Integrable (fun ω => pair (X T ω) f) P ∧
    Integrable (fun ω => pair (X s ω) (heat f ((T:ℝ)-s))) P ∧
    (∫ ω in B, pair (X T ω) f ∂P) = ∫ ω in B, pair (X s ω) (heat f ((T:ℝ)-s)) ∂P := by
  have hb := Lip.shifted_coeff ha hξ hγ hg
  obtain ⟨J,op,hJ⟩ := hx.operator hb.meas hb.nonneg T
  obtain ⟨I,hi,hI⟩ := hJ _ (backward_good T T f)
  obtain ⟨K,hk,hK⟩ := hJ _ (backward_good s T f)
  have hstop := backward_restrict hst.le hi hk
  have hm : Martingale I F P := by
    let H := fun (w : Ω) t y => shifted A ξ γ y (u t w y)
    have he : timeMarkField 1 (amp (shifted A ξ γ) u) (backward T T f) =
        driver (fun w r y => backward T T f (r,y) * H w r y) := by
      funext z
      simp only [timeMarkField,amp,Real.rpow_one,Real.coe_toNNReal _ (hb.nonneg _ _),driver,H]
    rw [he] at hi
    exact root_martingale hi (weighted_root hu (backward_bound T T f))
  let c := pair μ (heat f T)
  have ht : (fun ω => pair (X T ω) f) =ᵐ[P] (fun ω => c + I T ω) := by
    filter_upwards [op.terminal hx.paths.cadlag hx.paths.initial f hf,hI] with ω hw hw'
    exact hw.trans (congrArg (c + ·) hw')
  have hs : (fun ω => pair (X s ω) (heat f ((T:ℝ)-s))) =ᵐ[P] (fun ω => c + I s ω) := by
    filter_upwards [(op.restrict hst.le).smoothed_average hx.paths.cadlag hx.paths.initial
      (NNReal.coe_lt_coe.mpr hst) f hf,hK,hstop] with ω hw hw' hw''
    exact hw.trans (congrArg (c + ·) (hw'.trans hw''))
  have h := (martingale_const F P c).add hm
  refine ⟨(h.integrable T).congr ht.symm,(h.integrable s).congr hs.symm,?_⟩
  exact (integral_congr_ae (ae_restrict_of_ae ht)).trans ((h.setIntegral_eq hst.le hB).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hs.symm)))

end Unified.Local16
