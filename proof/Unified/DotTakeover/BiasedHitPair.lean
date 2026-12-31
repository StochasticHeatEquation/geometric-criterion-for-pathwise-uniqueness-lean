import Unified.Local16.BiasedHitOriginal14
import Unified.DotTakeover.OriginalRelativeShort
import Unified.DotTakeover.OccupationSharedReaders
import Unified.ManyLog.Physical

/-! L49 on the actual pair used by the sampling convention. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.JointSampling
open Unified.Local16.Window05 (massPower)
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.DotTakeover.SampleUpper (ordinaryRealizedKernel ordinary_realized_kernel)
open SHEG14.FirstHit SHEG14.FirstHit.BallGrid
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe w
set_option maxHeartbeats 2000000
variable {α γ C ζ τ x R q e : ℝ} {N : ℕ} {v : Fin N → ℝ≥0} {T : ℝ≥0}

/-- The initial probability is the given finite measure of mass one. -/
def startProbability (p : ManyLog.Pair.{w} α γ) : ProbabilityMeasure ℝ :=
  ⟨p.π₀.toMeasure, ⟨by rw [← FiniteMeasure.ennreal_mass,p.π_prob]; simp⟩⟩

theorem pair_upper (p : ManyLog.Pair.{w} α γ) :
    SchemePath p.input p.coef.scheme γ (upper p.base p.m (startProbability p)) p.X p.x := by
  have h : upper p.base p.m (startProbability p) = p.base + p.inc := by
    rw [p.inc_eq]
    rfl
  rw [h]
  exact p.upper

/-- The ordinary law used for the restart at every cut agrees with the
    chosen physical law for all finite deterministic starts. -/
theorem pair_ordinary (adm : RootAux.Admissible α γ) (p : ManyLog.Pair.{w} α γ) :
    ordinary (b:=p.coef) p.lower = ordinaryRealizedKernel adm p.input p.coef :=
  ordinary_eq (b:=p.coef) p.lower (ordinary_realized_kernel adm p.input p.coef)

/-- This includes overlapping gates, ties, misses and the empty grid. -/
theorem pair_gates (p : ManyLog.Pair.{w} α γ) (hv : Monotone v)
    (hvt : ∀ j, v j ≤ T) (H : Fin N → Set p.Ω)
    (hH : ∀ j, MeasurableSet[p.F (v j)] (H j)) {J : Set ℝ} (hJ : MeasurableSet J) (z : ℝ) :
    IsProbabilityMeasure p.Q ∧ IsStoppingTime p.F (stopped v H) ∧
    (∀ j, MeasurableSet[p.F (v j)] {ω | κ H ω = ↑j}) ∧
    MeasurableSet[p.F T] {ω | κ H ω = ⊤} ∧ MeasurableSet[p.F T] (hit H) ∧
    MeasurableSet[p.F T] (low p.X T J z) ∧ Measurable[p.F T] (observed p.X p.Y T J z H) ∧
    Integrable (observed p.X p.Y T J z H) p.Q ∧
    (∀ ω, κ H ω = ⊤ → observed p.X p.Y T J z H ω = 0) := by
  obtain ⟨a,b,c,d,f,g,h,k⟩ := sampling_gates (b:=p.coef)
    (pair_upper p) p.lower p.m_pos hv hH hvt hJ z
  exact ⟨a,b,c,d,f,g,h,k,fun _ hmiss => miss_zero _ _ _ _ _ _ hmiss⟩

theorem pair_profiles (p : ManyLog.Pair.{w} α γ) :
    ∀ᵐ ω ∂p.Q, ∀ t ≤ 2, IsProbabilityMeasure (gapProbability p.X p.Y t ω) :=
  sampling_profiles (b:=p.coef) (pair_upper p) p.lower p.m_pos

/-- The literal real expectation in the fixed-grid statement, together
    with its equivalent nonnegative integral for downstream use. -/
def HitBound (p : ManyLog.Pair.{w} α γ) (v : Fin N → ℝ≥0) (T : ℝ≥0) (J : Set ℝ)
    (ζ τ C rem : ℝ) : Prop :=
  ∀ H : Fin N → Set p.Ω, (∀ j, MeasurableSet[p.F (v j)] (H j)) →
    (∫ ω, (hit H).indicator (fun _ => (1:ℝ)) ω *
        (gapProbability p.X p.Y T ω).real J *
        {z | (p.X T z : Measure ℝ).real J ≤ ζ}.indicator (fun _ => (1:ℝ)) ω ∂p.Q) ≤
      (Real.exp 1*C)*ζ*τ^(-massPower α γ)*p.Q.real (hit H) + rem ∧
    (∫⁻ ω in hit H ∩ low p.X T J ζ, normalized p.X p.Y T (testOne J) ω ∂p.Q) ≤
      ENNReal.ofReal ((Real.exp 1*C)*ζ*τ^(-massPower α γ))*p.Q (hit H) + ENNReal.ofReal rem

/-- Only the actual fixed-lag Laplace inequalities enter the finite estimate.
    Disjoint first gates cost a single error, divided by this pair's mass. -/
theorem pair_hit_bound (adm : RootAux.Admissible α γ) (p : ManyLog.Pair.{w} α γ)
    (hv : Monotone v) (hvt : ∀ j, v j ≤ T) (hT : T ≤ 2)
    (hζ : 0 < ζ) (hτ : 0 < τ) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hδ : ∀ j, τ ≤ ((T-v j:ℝ≥0):ℝ) ∧ ((T-v j:ℝ≥0):ℝ) ≤ 2*τ)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hs : ∀ j, Hit27.ShortError (ordinaryRealizedKernel adm p.input p.coef (T-v j))
      (laplaceFunction J ζ) ((T-v j:ℝ≥0):ℝ) (massPower α γ) C e) :
    HitBound p v T J ζ τ C (Real.exp 1*ζ*(e/p.m)) := by
  intro H hH
  constructor
  · apply biased_hit_low_mass_real (b:=p.coef) adm (pair_upper p) p.lower p.m_pos hζ hτ
      hC he hv hH hvt hδ hT hJ
    rw [pair_ordinary adm p]
    exact hs
  · rw [show Real.exp 1*C*ζ = Real.exp 1*ζ*C by ring]
    exact biased_hit_low_mass_fixed_ordinary adm (pair_upper p) p.lower
      (upper_order _ _ _) p.m_pos v H T J hJ ζ τ C e hζ hτ hC he hv hH hvt hδ hT
      _ (ordinary_realized_kernel adm p.input p.coef) hs

/-- Original arbitrary deterministic grid. The sole rate hypothesis is
    exactly the paper's relative error at this ball and these lags.
    The remainder is chosen before the adapted events, for every n. -/
theorem pair_biased_hit_low_mass (adm : RootAux.Admissible α γ)
    (p : ℕ → ManyLog.Pair.{w} α γ) (hC : 0 ≤ C)
    (hv : Monotone v) (hvt : ∀ j, v j ≤ T) (hT : T ≤ 2)
    (hζ : 0 < ζ) (hτ : 0 < τ)
    (hδ : ∀ j, τ ≤ ((T-v j:ℝ≥0):ℝ) ∧ ((T-v j:ℝ≥0):ℝ) ≤ 2*τ)
    (x R q : ℝ)
    (hs : ∃ e : ℕ → ℝ, Tendsto (fun n => e n / (p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ j,
        OriginalRelativeShort (ordinaryRealizedKernel adm (p n).input (p n).coef (T-v j))
          (laplaceFunction (ball34 x R q) ζ) ((T-v j:ℝ≥0):ℝ) (massPower α γ) C (e n)) :
    ∃ rem : ℕ → ℝ, (∀ n, 0 ≤ rem n) ∧ Tendsto rem atTop (𝓝 0) ∧
      ∀ n, HitBound (p n) v T (ball34 x R q) ζ τ C (rem n) := by
  let err := fun n => gridError (ordinary (b:=(p n).coef) (p n).lower) v T
    (laplaceFunction (ball34 x R q) ζ) (massPower α γ) C
  have hm : MeasurableSet (ball34 x R q) := Metric.isOpen_ball.measurableSet
  have herr : Tendsto (fun n => err n / (p n).m) atTop (𝓝 0) := by
    apply (path_rate_iff (b:=fun n => (p n).coef) (fun n => (p n).lower) hC
      (fun n => (p n).m_pos) hζ x R q).mpr
    obtain ⟨e,he,h⟩ := hs
    refine ⟨e,he,?_⟩
    filter_upwards [h] with n hn j
    apply (pathError_iff (b:=(p n).coef) (p n).lower _ hm hζ).mpr
    rw [pair_ordinary adm (p n)]
    exact (hn j).shortError
  refine ⟨fun n => Real.exp 1*ζ*(err n/(p n).m),?_,low_error_vanish herr ζ,?_⟩
  · intro n
    have he : 0 ≤ err n := (gridError_spec hC).1
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hζ.le) (div_nonneg he (p n).m_pos.le)
  intro n
  apply pair_hit_bound adm (p n) hv hvt hT hζ hτ hC (gridError_spec hC).1 hδ hm
  rw [← pair_ordinary adm (p n)]
  exact (gridError_spec hC).2

end Unified.DotTakeover.JointSampling
#print axioms Unified.DotTakeover.JointSampling.startProbability
#print axioms Unified.DotTakeover.JointSampling.pair_upper
#print axioms Unified.DotTakeover.JointSampling.pair_ordinary
#print axioms Unified.DotTakeover.JointSampling.pair_gates
#print axioms Unified.DotTakeover.JointSampling.pair_profiles
#print axioms Unified.DotTakeover.JointSampling.HitBound
#print axioms Unified.DotTakeover.JointSampling.pair_hit_bound
#print axioms Unified.DotTakeover.JointSampling.pair_biased_hit_low_mass
