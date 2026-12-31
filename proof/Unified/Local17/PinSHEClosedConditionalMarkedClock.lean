/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/MarkedClock.lean. -/
module

public import Unified.Local17.PinSHEClosedConditionalHeatTail
public import Unified.Local17.PinSHEClosedConditionalInterpolation

/-! Conditional marked-clock at the r1986 source. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal
namespace G17Closed.Conditional
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def HeatMean (P : ℕ → Measure Ω) (μ : FiniteMeasure ℝ) (T : ℝ)
    (v : ℕ → Field Ω) : Prop :=
  ∀ n, 2 ≤ n → ∀ᵐ p ∂box T,
    (∫⁻ ω, v n ω p ∂P n) = heat μ (p.1 + 1 / (n : ℝ)) p.2

def FiniteSecond (P : ℕ → Measure Ω) (T : ℝ) (v : ℕ → Field Ω) : Prop :=
  ∀ n, 2 ≤ n → (∫⁻ ω, (normP (box T) 2 (v n) ω) ^ (2 : ℕ) ∂P n) < ∞

/-- Local obligation for this family. The caller retains its stochastic construction. -/
def MarkedSecondNorm (P : ℕ → Measure Ω) (μ : FiniteMeasure ℝ) (T α γ : ℝ)
    (v a : ℕ → Field Ω) : Prop :=
  FiniteSecond P T v → HeatMean P μ T v → SecondEstimate P (box T) α γ v a

theorem marked_clock_from_estimate (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (μ : FiniteMeasure ℝ) {T α γ : ℝ} (hT : 0 < T)
    (hα : 1 < α) (hα' : α ≤ 2) (hγ : 1 / α ≤ γ) (hγ' : γ < 1)
    (v a : ℕ → Field Ω) (hm : ∀ n, 2 ≤ n → Measurable (Function.uncurry (v n)))
    (mean : HeatMean P μ T v) (second : SecondEstimate P (box T) α γ v a) :
    ClockBounds P (box T) α v a outside := by
  let : SFinite (box T) := by unfold box; infer_instance
  have swap (n) (hn : 2 ≤ n) (S : Set (ℝ × ℝ)) :
      (∫⁻ ω, mass ((box T).restrict S) (v n) ω ∂P n) =
        ∫⁻ p in S, heat μ (p.1 + 1 / (n : ℝ)) p.2 ∂box T := by
    unfold mass
    rw [lintegral_lintegral_swap (hm n hn).aemeasurable]
    exact lintegral_congr_ae (ae_restrict_le (mean n hn))
  apply interpolation_clock P (box T) hα hα' hγ hγ' v a hm outside measurable_outside _ _ second
  · apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := T))
      (measure_lt_top μ.toMeasure univ))
    refine iSup_le fun n => iSup_le fun hn => ?_
    have eq := swap n hn univ
    rw [Measure.restrict_univ, heat_mass μ hT hn] at eq
    exact eq.le
  · convert heat_tail μ hT using 1
    funext A
    exact iSup_congr fun n => iSup_congr fun hn => swap n hn _

inductive Scheme (α : ℝ) where
  | power
  | regularized (ξ : ℝ) (hξ : 0 < ξ) (A : Set ℝ)
      (interval : OrdConnected A) (bounded : α < 2 → Bornology.IsBounded A)
      (full : α = 2 → A = univ)

def coefficient {α : ℝ} (b : Scheme α) (γ : ℝ) (n : ℕ) (y : ℝ) (r : ℝ≥0) : ℝ≥0∞ := by
  classical
  let z : ℝ := min (r : ℝ) n
  let shift (ξ : ℝ) := ENNReal.ofReal ((z + ξ) ^ γ - ξ ^ γ)
  exact if |y| ≤ n then
    match b with
    | .power => shift (1 / n)
    | .regularized ξ _ A _ _ _ => if y ∈ A then shift ξ else 0
  else 0

abbrev Density (Ω : Type*) := ℕ → Ω → ℝ × ℝ → ℝ≥0

def values (u : Density Ω) : ℕ → Field Ω := fun n ω p => u n ω p

def marks {α : ℝ} (b : Scheme α) (γ : ℝ) (u : Density Ω) : ℕ → Field Ω :=
  fun n ω p => coefficient b γ n p.2 (u n ω p)

/-- Conditional marked-clock for the two coefficients of finite-scheme.tex. -/
theorem marked_clock (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (μ : FiniteMeasure ℝ) {T α γ : ℝ} (hT : 0 < T)
    (hα : 1 < α) (hα' : α ≤ 2) (hγ : 1 / α ≤ γ) (hγ' : γ < 1)
    (b : Scheme α) (u : Density Ω)
    (hm : ∀ n, 2 ≤ n → Measurable (Function.uncurry (u n)))
    (finite : FiniteSecond P T (values u)) (mean : HeatMean P μ T (values u))
    (frontier : MarkedSecondNorm P μ T α γ (values u) (marks b γ u)) :
    ClockBounds P (box T) α (values u) (marks b γ u) outside :=
  marked_clock_from_estimate P μ hT hα hα' hγ hγ' _ _
    (fun n hn => ENNReal.continuous_coe.measurable.comp (hm n hn))
    mean (frontier finite mean)

/-- Input is definitionally the abbreviation ℕ → Unified.Paths.Field Ω at
Foundation e052f2e. Negative times are irrelevant on the positive box. -/
def fromPaths (w : ℕ → ℝ≥0 → Ω → ℝ → ℝ≥0) : Density Ω :=
  fun n ω p => w n p.1.toNNReal ω p.2

theorem fromPaths_measurable (w : ℕ → ℝ≥0 → Ω → ℝ → ℝ≥0)
    (hw : ∀ n, 2 ≤ n → Measurable (fun p : (ℝ≥0 × Ω) × ℝ => w n p.1.1 p.1.2 p.2))
    (n : ℕ) (hn : 2 ≤ n) : Measurable (Function.uncurry (fromPaths w n)) := by
  let f := fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal, p.1), p.2.2)
  have hf : Measurable f := by unfold f; fun_prop
  exact (hw n hn).comp hf

end
end G17Closed.Conditional
