import QZWeightedLanding
import QZQuantitativeReturn

/-! Feed the physical start family directly into the distributional argument.
No general box-return premise or new spectral witness is needed. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry
open scoped NNReal
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex)
open Theory14 (BoundarySolution)
universe v
variable {K : Law} {α γ j ρ : ℝ} {B : Polys} {μ : FiniteMeasure ℝ}
    {Ω : Type v} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem lower_from_hits (hm : μ ≠ 0) (sol : BoundarySolution Q F K α γ μ X u)
    (hr : 0 < ρ) (hits : StartHits.{v} K α γ μ ρ)
    (r : Regime α j (powerIndex α γ)) (sg : signs j (powerIndex α γ) B)
    (it : ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region,
      Integrable (fun ω => psi α j (powerIndex α γ) B h p.2 (X p.1.toNNReal ω)) Q) :
    ∃ b : ℝ, 0 < b ∧ ∀ h ∈ Ioo (0:ℝ) 2, ∀ p ∈ region,
      b * h^ρ ≤ expected Q X α j (powerIndex α γ) B h p := by
  let k := powerIndex α γ
  obtain ⟨L,hL,c,hc,hit⟩ := hits
  obtain ⟨a,ha,mn⟩ := psi_box r sg hL
  refine ⟨a * c / (5:ℝ)^ρ,by positivity,?_⟩
  intro h hh p hp
  have pos := hh.1
  let T := p.1 + h
  have ht : (T,p.2) ∈ extended := by
    refine ⟨⟨?_,?_⟩,hp.2⟩ <;> dsimp [T] <;> linarith [hp.1.1,hp.1.2,hh.2]
  have le : h ≤ T := by unfold T; linarith [hp.1.1]
  have tp := pos.trans_le le
  have path := (sol.data hm tp).1.1
  let Y := fun ω => zoomState (X p.1.toNNReal ω) h k p.2
  have my : Measurable Y := (focusMeas _ _ _).comp (path.adapted.measurable (i:=p.1.toNNReal))
  have mi : Integrable (fun ω => boxRead L (Y ω)) Q :=
    (integrable_const (1:ℝ)).indicator (my (box_meas L))
  have prob := hit Ω Q F X u sol T p.2 ht h pos le
  unfold atZoom at prob
  rw [show T-h = p.1 from add_sub_cancel_right _ _] at prob
  have rate := Real.rpow_le_rpow (div_nonneg pos.le (show (0:ℝ) ≤ 5 by norm_num))
    (div_le_div_of_nonneg_left pos.le tp ht.1.2) hr.le
  calc
    _ = a * (c * (h/5)^ρ) := by rw [Real.div_rpow pos.le (by norm_num)]; ring
    _ ≤ a * (∫ ω, boxRead L (Y ω) ∂Q) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left rate hc.le).trans prob) ha.le
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (mi.const_mul a) (it h hh p hp) (fun ω => mn h pos p.2 _)


end Unified.QuantZoom
