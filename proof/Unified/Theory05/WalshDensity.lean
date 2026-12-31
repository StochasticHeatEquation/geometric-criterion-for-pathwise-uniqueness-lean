import Unified.Theory05.WalshCoordinates

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P]

/-- D is the terminal density, Z its density process on the original filtration.
No lower bound or reciprocal density is needed for the forward implication. -/
structure Density (D : Ω → ℝ) (Z : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop where
  meas : Measurable D
  nonneg : ∀ᵐ ω ∂P, 0 ≤ D ω
  integrable : Integrable D P
  mass : (∫ ω, D ω ∂P) = 1
  conditional : ∀ t, P[D | F t] =ᵐ[P] Z t

variable {D : Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}

def law (P : Measure Ω) (D : Ω → ℝ) := P.withDensity fun ω => ENNReal.ofReal (D ω)

omit [IsProbabilityMeasure P] in
theorem Density.probability (h : Density D Z F P) : IsProbabilityMeasure (law P D) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable h.nonneg, h.mass, ENNReal.ofReal_one]

/-- Products must be true martingales after stopping Y, without stopping Z. -/
structure Weighted (D : Ω → ℝ) (Z Y : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop where
  adapted : Adapted F Y
  integrable : ∀ t, Integrable (fun ω => D ω * Y t ω) P
  product : Martingale (fun t ω => Z t ω * Y t ω) F P

theorem Density.event (h : Density D Z F P) (w : Weighted D Z Y F P) {t : ℝ≥0}
    {A : Set Ω} (ha : MeasurableSet[F t] A) :
    (∫ ω in A, Y t ω ∂law P D) = ∫ ω in A, Z t ω * Y t ω ∂P := by
  rw [law,restrict_withDensity (F.le _ _ ha),
    integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (∫ ω in A, (ENNReal.ofReal (D ω)).toReal • Y t ω ∂P) =
      ∫ ω in A, D ω * Y t ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h.nonneg] with ω hw
    rw [ENNReal.toReal_ofReal hw,smul_eq_mul]
  rw [he,← setIntegral_condExp (F.le _) (w.integrable t) ha]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  exact (condExp_mul_of_stronglyMeasurable_right (w.adapted t).stronglyMeasurable
    (w.integrable t) h.integrable).trans ((h.conditional t).mul EventuallyEq.rfl)

theorem Density.transfer (h : Density D Z F P) (w : Weighted D Z Y F P) :
    Martingale Y F (law P D) := by
  have := h.probability
  have hy (t) : Integrable (Y t) (law P D) := by
    rw [law,integrable_withDensity_iff_integrable_smul' h.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply (w.integrable t).congr
    filter_upwards [h.nonneg] with ω hw
    rw [ENNReal.toReal_ofReal hw,smul_eq_mul]
  refine ⟨fun t => (w.adapted t).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (hy t)
    (fun _ _ _ => (hy s).integrableOn) ?_ (w.adapted s).aestronglyMeasurable).symm
  intro A ha _
  rw [h.event w ha,h.event w (F.mono hst _ ha)]
  exact w.product.setIntegral_eq hst ha

def Products (D : Ω → ℝ) (Z : ℝ≥0 → Ω → ℝ) (M : Fin d → ℝ≥0 → Ω → ℝ)
    (B : Fin d → NoiseSet) (F : Filtration ℝ≥0 m) (P : Measure Ω) :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
    ∀ n, (∀ i, Weighted D Z (stoppedProcess (M i) (τ n)) F P) ∧
      ∀ i j, Weighted D Z (stoppedProcess
        (fun t ω => M i t ω * M j t ω - clock B i j t) (τ n)) F P

theorem Density.coordinates (h : Density D Z F P) {M : Fin d → ℝ≥0 → Ω → ℝ}
    {B : Fin d → NoiseSet} (hw : Products D Z M B F P) :
    Coordinates M B F (law P D) := by
  obtain ⟨τ,hs,hp⟩ := hw
  have hl : law P D ≪ P := withDensity_absolutelyContinuous _ _
  have ht : IsLocalizingSequence F τ (law P D) := {
    isStoppingTime := hs.isStoppingTime
    mono := hs.mono.filter_mono hl.ae_le
    tendsto_top := hs.tendsto_top.filter_mono hl.ae_le }
  exact ⟨τ,ht,fun n => ⟨fun i => h.transfer ((hp n).1 i), fun i j => h.transfer ((hp n).2 i j)⟩⟩

#print axioms Density.coordinates
end Theory05.Walsh
