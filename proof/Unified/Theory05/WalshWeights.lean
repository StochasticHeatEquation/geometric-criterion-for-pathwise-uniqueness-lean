import Unified.Theory05.WalshShift

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] {D : Ω → ℝ} {Z Y : ℝ≥0 → Ω → ℝ}

/-- Restricted to the observations at time t, the terminal law is already
given by the current likelihood. -/
theorem Density.trim_eq (h : Density D Z F P) (t : ℝ≥0) :
    (law P D).trim (F.le t) = (law P (P[D | F t])).trim (F.le t) := by
  refine @Measure.ext Ω (F t) _ _ ?_
  intro A ha
  have hn : 0 ≤ᵐ[P] P[D | F t] := condExp_nonneg h.nonneg
  rw [trim_measurableSet_eq _ ha,trim_measurableSet_eq _ ha,law,law,
    withDensity_apply _ (F.le t _ ha),withDensity_apply _ (F.le t _ ha),
    ← ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn (ae_restrict_of_ae h.nonneg),
    ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae hn),
    setIntegral_condExp (F.le _) h.integrable ha]

omit [IsProbabilityMeasure P] in
theorem density_integrable {f U : Ω → ℝ} (hu : Measurable U) (hn : 0 ≤ᵐ[P] U) :
    Integrable f (law P U) ↔ Integrable (fun ω => U ω * f ω) P := by
  rw [law,integrable_withDensity_iff_integrable_smul' hu.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hn] with ω h
  rw [ENNReal.toReal_ofReal h,smul_eq_mul]

theorem Density.weighted (h : Density D Z F P) (ha : Adapted F Y)
    (hm : Martingale (fun t ω => Z t ω * Y t ω) F P) :
    Weighted D Z Y F P := by
  refine ⟨ha,fun t => ?_,hm⟩
  apply (density_integrable h.meas h.nonneg).mp
  apply integrable_of_integrable_trim (F.le t)
  rw [h.trim_eq]
  refine Integrable.trim (F.le t) ?_ (ha t).stronglyMeasurable
  have hu : Measurable (P[D | F t]) :=
    (stronglyMeasurable_condExp.mono (F.le t)).measurable
  apply (density_integrable hu (condExp_nonneg h.nonneg)).mpr
  exact (hm.integrable t).congr ((h.conditional t).symm.mul EventuallyEq.rfl)

def ProductLaw (Z : ℝ≥0 → Ω → ℝ) (M : Fin d → ℝ≥0 → Ω → ℝ) (B : Fin d → NoiseSet)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
    ∀ n, (∀ i, Martingale (fun t ω => Z t ω * stoppedProcess (M i) (τ n) t ω) F P) ∧
      ∀ i j, Martingale (fun t ω => Z t ω * stoppedProcess
        (fun s x => M i s x * M j s x - clock B i j s) (τ n) t ω) F P

variable [F.IsComplete P]

theorem Density.weighted_of_pos (h : Density D Z F P)
    (hpos : ∀ t, ∀ᵐ ω ∂P, Z t ω ≠ 0)
    (hm : Martingale (fun t ω => Z t ω * Y t ω) F P) :
    Weighted D Z Y F P := by
  apply h.weighted _ hm
  intro t A ha
  have hz : Measurable[F t] (P[D | F t]) := stronglyMeasurable_condExp.measurable
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (((hm.1 t).measurable.div hz) ha)
  filter_upwards [h.conditional t,hpos t] with ω he hn
  change Y t ω ∈ A ↔ Z t ω * Y t ω / P[D | F t] ω ∈ A
  rw [he,mul_div_cancel_left₀ _ hn]

variable {M : Fin d → ℝ≥0 → Ω → ℝ} {B : Fin d → NoiseSet}

theorem Density.products (h : Density D Z F P)
    (hpos : ∀ t, ∀ᵐ ω ∂P, Z t ω ≠ 0)
    (hw : ProductLaw Z M B F P) : Products D Z M B F P := by
  obtain ⟨τ,hτ,hm⟩ := hw
  exact ⟨τ,hτ,fun n => ⟨fun i => h.weighted_of_pos hpos ((hm n).1 i),
    fun i j => h.weighted_of_pos hpos ((hm n).2 i j)⟩⟩

#print axioms Density.products
end Theory05.Walsh
