import Unified.Theory05.WalshWeights
import Unified.Theory05.GridSampling

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] {D : Ω → ℝ} {Z Y : ℝ≥0 → Ω → ℝ}

/-- Conversely, terminal-law integrability suffices for the current-time
product. Only Y will be stopped, never the likelihood process Z. -/
theorem Density.pull (h : Density D Z F P) (hz : StronglyAdapted F Z)
    (hy : Martingale Y F (law P D)) :
    Martingale (fun t ω => Z t ω * Y t ω) F P := by
  have := h.probability
  have hi (t) := (density_integrable h.meas h.nonneg).mp (hy.integrable t)
  have hc (t) : P[(fun ω => D ω * Y t ω) | F t] =ᵐ[P] fun ω => Z t ω * Y t ω :=
    (condExp_mul_of_stronglyMeasurable_right (hy.1 t) (hi t) h.integrable).trans
      ((h.conditional t).mul EventuallyEq.rfl)
  have hp (t) := integrable_condExp.congr (hc t)
  have ha (t) := (hz t).mul (hy.1 t)
  have he (t) {A : Set Ω} (hA : MeasurableSet[F t] A) :
      (∫ ω in A, Z t ω * Y t ω ∂P) = ∫ ω in A, Y t ω ∂law P D := by
    rw [integral_congr_ae (ae_restrict_of_ae (hc t).symm),setIntegral_condExp (F.le _) (hi t) hA,
      law,restrict_withDensity (F.le _ _ hA),
      integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h.nonneg] with ω hw
    rw [ENNReal.toReal_ofReal hw,smul_eq_mul]
  refine ⟨ha,fun {s t} hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (hp t)
    (fun _ _ _ => (hp s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro A hA _
  rw [he s hA,he t (F.mono hst _ hA),hy.setIntegral_eq hst hA]

variable [F.IsComplete P]

theorem Density.pull_stop (h : Density D Z F P) (hz : StronglyAdapted F Z)
    (hd : ∀ᵐ ω ∂P, 0 < D ω)
    (hy : Martingale Y F (law P D))
    (hc : ∀ᵐ ω ∂law P D, Continuous (fun t => Y t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    Martingale (fun t ω => Z t ω * stoppedProcess Y τ t ω) F P := by
  have := h.probability
  have hac : P ≪ law P D := withDensity_absolutelyContinuous' h.meas.ennreal_ofReal.aemeasurable
    (hd.mono fun _ hw => (ENNReal.ofReal_pos.mpr hw).ne')
  have : F.IsComplete (law P D) := Filtration.IsComplete.of_absolutelyContinuous hac
  exact h.pull hz (Grid.sample hy hc hτ)

#print axioms Density.pull_stop
end Theory05.Walsh
