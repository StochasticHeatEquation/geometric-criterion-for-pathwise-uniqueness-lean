import Unified.Local16.UniformClockRootMain
import Unified.Local16.UniformClockRootPaths

/- Both powers and all admissible regularized coefficients, including
   the white full-space case. The only moment input is MassBudget. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred amplitude_le)
universe w
namespace Unified.Local16.ClockRoot
open RootAux

variable {Ω : Type w} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [F.IsComplete P]
    {T M : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω} {X : Paths.Process Ω}

/-- The two original weak equations, with the original reference measure. -/
def Driver.Equation (d : Driver P F a) : Scheme a → ℝ → FiniteMeasure ℝ →
    Paths.Process Ω → Paths.Field Ω → Prop :=
  match d with
  | .white W => WhiteEquation W
  | .marked D => MarkedEquation D

def Both (d : Driver P F a) (s : Scheme a) (γ : ℝ) (T M : ℝ≥0)
    (μ : FiniteMeasure ℝ) (u : Paths.Field Ω) (C : ℝ≥0∞) : Prop :=
  (∀ m : ℝ, 0 < m → ∃ N,
    Stopped d T γ M μ u (amplitude s γ u) (ENNReal.ofReal m) N ∧
      (∫⁻ ω, ‖U T μ N ω‖ₑ ∂P) +
        (∫⁻ ω, B T a (amplitude s γ u) (ENNReal.ofReal m) ω ^ (1/a:ℝ) ∂P) ≤ C) ∧
  ((∫⁻ ω, fullNorm T u ω ∂P) +
    (∫⁻ ω, accrued a (amplitude s γ u) ω T ^ (1/a:ℝ) ∂P) ≤ C)

variable {d : Driver P F a} {s : Scheme a}

omit [IsProbabilityMeasure P] in
theorem amplitude_growth (h : Admissible a γ) (s : Scheme a) :
    Growth T P a γ u (amplitude s γ u) := by
  have ha := zero_lt_one.trans h.lower
  filter_upwards with ω
  filter_upwards with p
  have hle := ENNReal.ofReal_le_ofReal (amplitude_le (v:=u) s h.pos.le h.sub.le p.1.toNNReal ω p.2)
  rw [ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) h.pos.le,
    ENNReal.ofReal_coe_nnreal] at hle
  unfold Clock.power
  rw [mul_comm a γ, ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow hle ha.le

theorem original (q : d.Equation s γ μ X u) (T : ℝ≥0) :
    Paths.PredictableField F.predictable u ∧
    (∀ᵐ ω ∂P, accrued a (amplitude s γ u) ω T ≠ ∞) ∧
    ∃ J, d.Integral Conv.basis T (Conv.integrand T 1 (amplitude s γ u)) J ∧
      ∀ᵐ ω ∂P, Conv.Represents T μ u J ω := by
  cases d with
  | white W =>
    change WhiteEquation W s γ μ X u at q
    obtain ⟨J,j,r⟩ := Conv.RootPath.white_mild q T
    refine ⟨q.choose.predictable,?_,J,⟨_,_,j⟩,r.mono fun _ h => h.2⟩
    filter_upwards [Gaussian.RootPath.clock q T] with ω hw
    simpa only [accrued,mul_one] using hw.ne
  | @marked δ D =>
    change MarkedEquation D s γ μ X u at q
    obtain ⟨J,j,r⟩ := Conv.RootPath.marked_mild q T
    refine ⟨q.choose.predictable,?_,J,j,r.mono fun _ h => h.2⟩
    filter_upwards [Stable.RootPath.clock q T] with ω hw
    simpa only [accrued,mul_one] using hw.ne

theorem scheme (hT : 0 < T) (h : Admissible a γ) (hM : μ.toMeasure univ ≤ (M:ℝ≥0∞))
    (q : d.Equation s γ μ X u) (hl : MassBudget P T μ u) :
    constant T a γ M ≠ ∞ ∧ Both d s γ T M μ u (constant T a γ M) := by
  obtain ⟨hu,hf,J,j,hr⟩ := original q T
  have hv := amplitude_pred s γ hu
  have hg := amplitude_growth (P:=P) (T:=T) (u:=u) h s
  exact ⟨constant_fin h T M,
    (uniform_stopped_clock_root hT h hM hu hv hg hf hl j hr).2,
    (uniform_full_clock_root hT h hM hu hv hg hf hl j hr).2⟩

/-- The same constant precedes all probability spaces, drivers and
    schemes. No assumption on a higher moment of the clock or the field. -/
theorem uniform_scheme_clock_root (T M : ℝ≥0) (hT : 0 < T) (h : Admissible a γ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {Ω : Type w} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [F.IsComplete P]
        (d : Driver P F a) (s : Scheme a) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
        (u : Paths.Field Ω), μ.toMeasure univ ≤ (M:ℝ≥0∞) →
        d.Equation s γ μ X u → MassBudget P T μ u → Both d s γ T M μ u C := by
  refine ⟨constant T a γ M,constant_fin h T M,?_⟩
  intro Ω mΩ P iP F iF cF d s μ X u hM q hl
  exact (scheme hT h hM q hl).2

end Unified.Local16.ClockRoot
