import Unified.Local16.UniformClockRootScheme
import Unified.Local16.UniformClockRootPlateau
import Unified.TailProjected

/- Only the moment and integrability part of regularized-bounds. The
   conditional-mean and martingale conclusions are separate tasks. -/
noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.ClockRoot
open RootAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {T M : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X : Paths.Process Ω} {s : Scheme a}

def realField (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) := (u p.1.toNNReal ω p.2 : ℝ)
def scalar (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) := (u t ω y : ℝ)

theorem realField_meas (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    Measurable (realField u ω) := by
  have hm := (Clock.measurable_power hu 1 ω).ennreal_toReal
  have hu' : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2) := by
    simpa [Clock.power] using hm
  exact NNReal.continuous_coe.measurable.comp hu'

theorem norm_two (hu : Paths.PredictableField F.predictable u) (T : ℝ≥0) (ω : Ω) :
    eLpNorm (realField u ω) 2 (Clock.spaceTime T) = fullNorm T u ω := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (realField_meas hu ω).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [realField,fullNorm,accrued,Clock.power,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]

theorem norm_one (hu : Paths.PredictableField F.predictable u) (T : ℝ≥0) (ω : Ω) :
    eLpNorm (realField u ω) 1 (Clock.spaceTime T) = mass T u ω := by
  rw [eLpNorm_one_eq_lintegral_eNorm (realField_meas hu ω).aestronglyMeasurable]
  simp only [realField,mass,read,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]

theorem tail_clock (hv : Paths.PredictableField F.predictable v) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    Tail.clock a 0 T (scalar v) ω = accrued a v ω T := by
  rw [accrued,Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hv a ω).aemeasurable]
  simp only [Tail.clock,scalar,Clock.power,NNReal.coe_zero,
    Real.eNorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

theorem marked_clock (hv : Paths.PredictableField F.predictable v)
    (δ : Stable.Index) (T : ℝ≥0) (ω : Ω) :
    Stable.amplitudeClock δ (fun w t y => (v t w y : ℝ)) 0 T ω = accrued δ.val v ω T :=
  (Stable.amplitudeClock_eq δ (scalar v) 0 T ω).trans (tail_clock hv δ.val T ω)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {d : Driver P F a}

theorem scheme_bounds (hT : 0 < T) (h : Admissible a γ) (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞))
    (q : d.Equation s γ μ X u) (hl : MassBudget P T μ u) :
    constant T a γ M ≠ ∞ ∧
    (∀ᵐ ω ∂P, Tail.clock a 0 T (scalar (amplitude s γ u)) ω < ∞ ∧
      MeasureTheory.MemLp (realField u ω) 2 (Clock.spaceTime T) ∧ MeasureTheory.MemLp (realField u ω) 1 (Clock.spaceTime T)) ∧
    (∫⁻ ω, eLpNorm (realField u ω) 2 (Clock.spaceTime T) ∂P) +
      (∫⁻ ω, Tail.clock a 0 T (scalar (amplitude s γ u)) ω ^ (1/a:ℝ) ∂P) ≤ constant T a γ M := by
  obtain ⟨hc,_,hb⟩ := scheme hT h hM q hl
  obtain ⟨hu,hf,_⟩ := original q T
  simp_rw [norm_two hu,tail_clock (amplitude_pred _ _ hu)]
  refine ⟨hc,?_,hb⟩
  have fi := ae_lt_top (mass_meas (T:=T) hu) (μ:=P)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hl)
  have hs : Measurable (fullNorm T u) := ((accrued_past hu 2 T).mono (F.le T) le_rfl).pow_const _
  have ft := ae_lt_top hs (μ:=P) (ne_top_of_le_ne_top hc ((le_add_right le_rfl).trans hb))
  filter_upwards [fi,ft,hf] with ω hi ht hw
  exact ⟨lt_top_iff_ne_top.mpr hw,
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((norm_two hu _ _).le.trans_lt ht),
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr ((norm_one hu _ _).le.trans_lt hi)⟩

theorem roots (h : Admissible a γ) (q : d.Equation s γ μ X u)
    (hl : ∀ T : ℝ≥0, 0 < T → MassBudget P T μ u) (T : ℝ≥0) :
    (∫⁻ ω, Tail.clock a 0 T (scalar (amplitude s γ u)) ω ^ (1/a:ℝ) ∂P) < ∞ := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with he|ht
  · have ha := inv_pos.mpr (zero_lt_one.trans h.lower)
    rw [← he]
    simp [Tail.clock, ENNReal.zero_rpow_of_pos ha]
  have hm : μ.toMeasure univ ≤ (μ.toMeasure univ).toNNReal :=
    (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm.le
  obtain ⟨hc,_,hb⟩ := scheme_bounds ht h hm q (hl T ht)
  exact lt_of_le_of_lt ((le_add_left le_rfl).trans hb) (lt_top_iff_ne_top.mpr hc)

theorem marked_roots {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {s : Scheme δ.val}
    (h : Admissible δ.val γ) (q : MarkedEquation D s γ μ X u)
    (hl : ∀ T : ℝ≥0, 0 < T → MassBudget P T μ u) (T : ℝ≥0) :
    (∫⁻ ω, Stable.amplitudeClock δ (fun w t y => (amplitude s γ u t w y : ℝ))
      0 T ω ^ (1/δ.val:ℝ) ∂P) < ∞ := by
  simp_rw [marked_clock (amplitude_pred s γ q.choose.predictable)]
  have hr := roots (d:=.marked D) (s:=s) (X:=X) h q hl T
  simpa only [tail_clock (amplitude_pred s γ q.choose.predictable)] using hr

end Unified.Local16.ClockRoot
