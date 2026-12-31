import OB28LocalFocusSquare

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.TerminalInterval
variable {X Y : Paths.Process Ω} {d K : ℝ} {s t : ℝ≥0}

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Strong.Reader E} {R N : Ω → E} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}

open Unified.Local17.Physical (focus powerIndex)
open Unified.Local17.Zoom (process changed field noise)
open Unified.Local17.Zoom.Jump (scaledPRM)
open Dot03Bridge.ScaleScheme (pre pre_bounded pre_interval zoom)
variable {T : ℝ≥0}

/-- The ordinary start in the length-two log-gain lemma, with actual
probability distribution π and actual tilted integral. -/
def UnitGain (α γ : ℝ) : Prop :=
  ∀ Cstar G : ℝ, 0 < Cstar → 0 < G →
    ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
    ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (b : Strong.Fixed α) (μ ν : FiniteMeasure ℝ)
        (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (d : ℝ)
        (π : Measure ℝ) [IsProbabilityMeasure π],
        SchemePath D b.scheme γ μ X u → SchemePath D b.scheme γ ν Y v →
        (∀ᵐ w ∂P, ∀ t ≤ 2, (Y t w).toMeasure ≤ (X t w).toMeasure) →
        μ.toMeasure = ν.toMeasure + ENNReal.ofReal d • π →
        b.ξ ≤ η → Set.Icc (-R) R ⊆ b.A →
        (∫⁻ y, squareCost y ∂π) ≤ ENNReal.ofReal Cstar →
        HeatStart.evolve ν 64 0 ≤ Cstar → m0 ≤ d → d ≤ z →
        let Q := Bias.law P (ratio X Y d) 2
        G ≤ ∫ w, min K (Real.log (ratio X Y d 2 w)) ∂Q

theorem init_law (h : ν.toMeasure ≤ μ.toMeasure) (hd : 0 < pairGap μ ν) :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧
      μ.toMeasure = ν.toMeasure + ENNReal.ofReal (pairGap μ ν) • π ∧
      (∫⁻ y, squareCost y ∂π) = initSquare μ ν := by
  let δ : FiniteMeasure ℝ := ⟨μ.toMeasure-ν.toMeasure,inferInstance⟩
  have e : ν + δ = μ := by
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le h)
  have he : pairGap μ ν = (δ.mass : ℝ) := by
    have hm := mass_increment ν δ
    rw [e] at hm
    exact hm
  let c := ENNReal.ofReal (pairGap μ ν)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hd).ne'
  have eq : c = δ.toMeasure Set.univ := by
    unfold c
    rw [he,ENNReal.ofReal_coe_nnreal,FiniteMeasure.ennreal_mass]
  refine ⟨c⁻¹ • δ.toMeasure,⟨?_⟩,?_,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,← eq,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top]
  · change μ.toMeasure = ν.toMeasure + c • c⁻¹ • δ.toMeasure
    rw [smul_smul,ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top,one_smul,add_comm]
    exact (Measure.sub_add_cancel_of_le h).symm
  · rw [lintegral_smul_measure,smul_eq_mul,eq]
    rfl

theorem biased_pay (x : SchemePath D b.scheme γ μ X u)
    (y : SchemePath D b.scheme γ ν Y v)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (hd : 0 < d) (K : ℝ) :
    (∫ w, min K (Real.log (ratio X Y d 2 w)) ∂Bias.law P (ratio X Y d) 2) =
      ∫ w, gainPay K d (massDifference X Y w 2) ∂P := by
  have mm : Measurable (ratio X Y d 2) :=
    (((gap_martingale (d:=D) (b:=b) x y).1 2).measurable.mono (F.le _) le_rfl).div_const d
  rw [Bias.law,integral_withDensity_eq_integral_toReal_smul mm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ratio_nonneg ho hd] with w hw
  rw [ENNReal.toReal_ofReal (hw 2),smul_eq_mul]
  rfl

end SHEUnified.DC30
end
#check SHEUnified.DC30.init_law
#print axioms SHEUnified.DC30.init_law
#check SHEUnified.DC30.biased_pay
#print axioms SHEUnified.DC30.biased_pay
