import CMConditionalShift
import CMGaussianPrice

/-! Conditional integral identity with the genuine likelihood, valid
for any measurable initial statistic. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    {A : Type*} [MeasurableSpace A] {g : Ω → A}

variable {f : A × NoiseRecord → ℝ}

def shifted (g : Ω → A) (B : NoiseSet) (f : A × NoiseRecord → ℝ) (ω : Ω) :=
  f (g ω,translate (unitCell B) (totalWhite W ω))

def weighted (g : Ω → A) (B : NoiseSet) (f : A × NoiseRecord → ℝ) (ω : Ω) :=
  cellPrice W B 1 ω * f (g ω,totalWhite W ω)

theorem weighted_lintegral (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hg : Measurable[F 0] g) (mf : Measurable f) {E : Set Ω} (he : MeasurableSet[F 0] E) :
    (∫⁻ ω in E, ENNReal.ofReal (shifted W g B f ω) ∂P) =
      ∫⁻ ω in E, ENNReal.ofReal (weighted W g B f ω) ∂P := by
  refine (set_formula W B hB hg mf.ennreal_ofReal he).trans ?_
  apply lintegral_congr; intro ω
  simp only [weighted,cellPrice,cellVariable,Function.comp_apply,one_mul,tilt,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem conditional_formula (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hg : Measurable[F 0] g) (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hi : Integrable (weighted W g B f) P) :
    Integrable (shifted W g B f) P ∧
      P[shifted W g B f | F 0] =ᵐ[P] P[weighted W g B f | F 0] := by
  have ms : Measurable (shifted W g B f) :=
    mf.comp ((hg.mono (F.le 0) le_rfl).prodMk
      ((measurable_translate _).comp (total_meas W)))
  have ep := weighted_lintegral W B hB hg mf (MeasurableSet.univ (α:=Ω))
  rw [Measure.restrict_univ] at ep
  have hf' : (∫⁻ ω, ENNReal.ofReal (shifted W g B f ω) ∂P) ≠ ∞ := by
    rw [ep]
    refine ne_top_of_le_ne_top hi.2.ne (lintegral_mono fun ω => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hs : Integrable (shifted W g B f) P := by
    refine (integrable_toReal_of_lintegral_ne_top ms.ennreal_ofReal.aemeasurable hf').congr ?_
    exact ae_of_all _ fun ω => ENNReal.toReal_ofReal (hf _)
  refine ⟨hs,EventuallyEq.symm ?_⟩
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le 0) hs
    (fun E _ _ => integrable_condExp.integrableOn) _ stronglyMeasurable_condExp.aestronglyMeasurable
  intro E he _
  have hp : 0 ≤ᵐ[P.restrict E] weighted W g B f :=
    ae_of_all _ fun ω => mul_nonneg (Real.exp_pos _).le (hf _)
  have hp' : 0 ≤ᵐ[P.restrict E] shifted W g B f := ae_of_all _ fun ω => hf _
  rw [setIntegral_condExp (F.le 0) hi he,
    integral_eq_lintegral_of_nonneg_ae hp hi.integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hp' ms.aestronglyMeasurable,
    weighted_lintegral W B hB hg mf he]

end DotCM.Mix
#check @DotCM.Mix.weighted_lintegral
#print axioms DotCM.Mix.weighted_lintegral
#check @DotCM.Mix.conditional_formula
#print axioms DotCM.Mix.conditional_formula
