import Actual.L1Tight
import Unified.Local16.RegBoundsActual
import Unified.DotTakeover.WeakHeat24

/- Original solutions, two stochastic drivers and a common deterministic mass budget. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T B : ℝ≥0} {μ : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d : ClockRoot.Driver P F a} {c : Scheme a}


theorem input (h : SchemePath d c γ μ Z u) :
    d.Equation c γ μ Z u ∧ RootAux.Admissible a γ := by
  cases d with
  | white W =>
    change Series.WhitePath W c γ μ Z u at h
    exact ⟨⟨h.data,h.equation⟩,by norm_num,le_rfl,h.range.1,h.range.2⟩
  | @marked δ D =>
    change Series.MarkedPath D c γ μ Z u at h
    exact ⟨⟨h.data,h.equation⟩,δ.property.1,δ.property.2.le,h.range.1,h.range.2⟩

theorem pred (h : SchemePath d c γ μ Z u) : Paths.PredictableField F.predictable u :=
  (ClockRoot.original (input h).1 0).1

theorem represented (h : SchemePath d c γ μ Z u) :
    SHEClosed.Actual.Limit.represents P SHEClosed.Actual.PathSpace.read
      (SHEClosed.Actual.PathSpace.path u) u := by
  apply SHEClosed.Actual.PathSpace.path_rep
  filter_upwards [(regularized_bounds h le_rfl).1.energy.paths] with ω he
  refine ⟨(SHEClosed.Weighted.field_measurable F (pred h)).comp
    (f:=fun z : ℝ × ℝ => (ω,z)) (measurable_const.prodMk measurable_id),?_,?_⟩
  · intro n
    rw [strip_eq]
    exact memLp_one_iff_integrable.mpr (he n).2.2
  · intro n
    rw [strip_eq]
    exact (he n).2.1

theorem field_moments (h : SchemePath d c γ μ Z u) (hb : μ.mass ≤ B) (T : ℝ≥0) :
    (∫⁻ ω, fullNorm T u ω ∂P) +
      (∫⁻ ω, accrued a (amplitude c γ u) ω T ^ (1/a:ℝ) ∂P) ≤ constant T a γ B := by
  have he := (regularized_bounds h hb).1.energy.bound T
  simp_rw [RegularizedBounds.physicalNorm,← RegularizedBounds.window,norm_two (pred h),
    RegularizedBounds.physical_root_eq] at he
  exact he

/-- Restricted expectations use the mean of the predictable field a.e. on the strip. -/
theorem restricted_mean (h : SchemePath d c γ μ Z u) (T : ℕ) (S : Set (ℝ × ℝ)) :
    (∫⁻ ω, ∫⁻ z in S, read u ω z ∂Clock.spaceTime T ∂P) =
      ∫⁻ z in S, ENNReal.ofReal (HeatStart.evolve μ z.1 z.2) ∂Clock.spaceTime T := by
  have hm := (regularized_bounds h le_rfl).1.heat.field T
  rw [← RegularizedBounds.window] at hm
  rw [lintegral_lintegral_swap (f:=read u) (read_meas (pred h)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hm] with z hz
  rw [← hz.2,ofReal_integral_eq_lintegral_ofReal hz.1
    (ae_of_all _ (fun _ => NNReal.coe_nonneg _))]
  simp only [ClockRoot.read,ENNReal.ofReal_coe_nnreal]

def partRoot (T : ℕ) (a : ℝ) (v : Paths.Field Ω) (S : Set (ℝ × ℝ)) (ω : Ω) :=
  (∫⁻ z in S, read v ω z ^ a ∂Clock.spaceTime T) ^ (1/a:ℝ)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem partRoot_meas (hv : Paths.PredictableField F.predictable v) (T : ℕ) (a : ℝ)
    (S : Set (ℝ × ℝ)) : Measurable (partRoot T a v S) :=
  ((read_meas hv).pow_const a).lintegral_prod_right'.pow_const (1/a:ℝ)

/-- The endpoint a*γ=1 is included. Integrate the pathwise inequality by
    probability Hölder, using only first moments of the L² norm. -/
theorem restricted_amplitude (h : SchemePath d c γ μ Z u) (hb : μ.mass ≤ B)
    (T : ℕ) (S : Set (ℝ × ℝ)) :
    (∫⁻ ω, partRoot T a (amplitude c γ u) S ω ∂P) ≤
      (∫⁻ z in S, ENNReal.ofReal (HeatStart.evolve μ z.1 z.2) ∂Clock.spaceTime T) ^
        RootAux.expL a γ * constant T a γ B ^ RootAux.expH a γ := by
  have ha := (input h).2
  have hu := pred h
  obtain ⟨hl,hh,he,_⟩ := RootAux.exponents ha
  have hm : Measurable (fun ω => ∫⁻ z in S, read u ω z ∂Clock.spaceTime T) :=
    (read_meas hu).lintegral_prod_right
  have hn : Measurable (fullNorm T u) :=
    ((accrued_past hu 2 T).mono (F.le T) le_rfl).pow_const (1/2:ℝ)
  rw [← restricted_mean h]
  refine le_trans ?_ ((RootAux.prob_powers (P:=P) hm hn hl hh (he.le.trans ha.sub.le)).trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (le_trans le_self_add
      (field_moments h hb T)) hh) _))
  apply lintegral_mono_ae
  filter_upwards [growth_root (zero_lt_one.trans ha.lower)
    (amplitude_growth (P:=P) (T:=T) (u:=u) ha c)] with ω hw
  have hr : Measurable (read u ω) :=
    (read_meas hu).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  have h2 : (∫⁻ z in univ, read u ω z ^ (2:ℝ) ∂(Clock.spaceTime T).restrict S) ^
      (1/2:ℝ) ≤ fullNorm T u ω := by
    rw [Measure.restrict_univ]
    exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)
  have ht := RootAux.interpolate ha ((Clock.spaceTime T).restrict S) univ hr
    (ae_restrict_of_ae (ae_restrict_of_ae hw)) h2
  rw [Measure.restrict_univ] at ht
  exact ht

end Group02.RegDensity
