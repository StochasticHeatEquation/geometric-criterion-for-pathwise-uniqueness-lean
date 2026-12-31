import DotBias6.WhiteStoppedLaws
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X Y Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


open Unified.Local16
variable {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

variable [IsProbabilityMeasure P]

theorem ratio_lintegral (hm : Martingale X F P) (hp : ∀ t ω, 0 < X t ω)
    (hst : s ≤ t) {E : Set Ω} (he : MeasurableSet[F s] E) :
    (∫⁻ ω in E, ENNReal.ofReal (X t ω / X s ω) ∂P) = P E := by
  let f := E.indicator fun ω => ENNReal.ofReal ((X s ω)⁻¹)
  have hf : Measurable[F s] f := (hm.1 s).measurable.inv.ennreal_ofReal.indicator he
  have g := Bias.project hm (ae_of_all _ fun ω r => (hp r ω).le) hst hf
  rw [Bias.law,lintegral_withDensity_eq_lintegral_mul _
    (((hm.1 t).measurable.mono (F.le t) le_rfl).ennreal_ofReal) (hf.mono (F.le s) le_rfl)] at g
  have he' := F.le s _ he
  have eq (r) : (∫⁻ ω, ENNReal.ofReal (X r ω) * f ω ∂P) =
      ∫⁻ ω in E, ENNReal.ofReal (X r ω / X s ω) ∂P := by
    rw [← lintegral_indicator he']
    apply lintegral_congr
    intro ω
    by_cases hw : ω ∈ E
    · simp only [f,indicator_of_mem hw,div_eq_mul_inv,ENNReal.ofReal_mul (hp r ω).le]
    · simp only [f,indicator_of_notMem hw,mul_zero]
  simp only [Pi.mul_apply] at g
  rw [eq t,eq s] at g
  simpa only [div_self (hp s _).ne',ENNReal.ofReal_one,setLIntegral_one] using g

#print axioms ratio_lintegral
end DotBias6
