import Unified.Local16.BiasedHitPath14

/- Original V8 biased-hit-low-mass result. At fixed positive τ, ζ and
   fixed deterministic grid, the only limiting input is the manuscript's
   uniform oₙ(m) error on the specified two-start ordinary Laplace tests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Local16 Unified.Local16.Window05
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable


variable {α γ : ℝ}
  {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {F : ∀ n, Filtration ℝ≥0 (m n)}
  [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
  {D : ∀ n, ClockRoot.Driver (P n) (F n) α} {b : ℕ → Strong.Fixed α}
  {X Y : ∀ n, Paths.Process (Ω n)} {u w : ∀ n, Paths.Field (Ω n)}
  {ν : ℕ → FiniteMeasure ℝ} {π₀ : ℕ → ProbabilityMeasure ℝ} {d : ℕ → ℝ}
  {N : ℕ} {v : Fin N → ℝ≥0} {T : ℝ≥0} {ζ τ C : ℝ}

/-- The paper's uniform rate stated directly on the regularized solutions
    is equivalent to the rate of the exact grid error. Signed majorants
    are allowed, since taking absolute values preserves the rate. -/
theorem path_rate_iff
    (hY : ∀ n, SchemePath (D n) (b n).scheme γ (ν n) (Y n) (w n))
    (hC : 0 ≤ C) (hd : ∀ n, 0 < d n) (hζ : 0 < ζ) (x R₀ unit : ℝ) :
    Tendsto (fun n => gridError (ordinary (b:=b n) (hY n)) v T
      (laplaceFunction (ball34 x R₀ unit) ζ) (massPower α γ) C / d n) atTop (𝓝 0) ↔
    ∃ e : ℕ → ℝ, Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i, pathError (D n) (b n) γ (T-v i) (ball34 x R₀ unit) ζ C (e n) := by
  rw [uniform_errors_iff (b:=b) hY hC hd x R₀ unit]
  have hJ : MeasurableSet (ball34 x R₀ unit) := Metric.isOpen_ball.measurableSet
  constructor
  · rintro ⟨e,he,hs⟩
    refine ⟨e,he,?_⟩
    filter_upwards [hs] with n hn i
    exact (pathError_iff (b:=b n) (hY n) _ hJ hζ).mpr (hn.2 i)
  · rintro ⟨e,he,hs⟩
    refine ⟨fun n => |e n|,?_,?_⟩
    · have ha := he.abs
      rw [abs_zero] at ha
      apply ha.congr'
      filter_upwards with n
      rw [abs_div,abs_of_pos (hd n)]
    · filter_upwards [hs] with n hn
      refine ⟨abs_nonneg _,?_⟩
      intro i l inc
      have h := (pathError_iff (b:=b n) (hY n) _ hJ hζ).mp (hn i) l inc
      exact h.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (le_abs_self _) _) (Laplace30.value_nn _ _ _))

/-- Original first-hit low-mass inequality on both actual drivers. The
    uniform oₙ(m) hypothesis is only at the original ball and lags. The
    same remainder works simultaneously for all adapted event families. -/
theorem biased_hit_low_mass_original
    (adm : RootAux.Admissible α γ) (hC : 0 ≤ C)
    (hX : ∀ n, SchemePath (D n) (b n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (u n))
    (hY : ∀ n, SchemePath (D n) (b n).scheme γ (ν n) (Y n) (w n))
    (hd : ∀ n, 0 < d n)
    (hv : Monotone v) (hvt : ∀ i, v i ≤ T) (hT : T ≤ 2)
    (hζ : 0 < ζ) (hτ : 0 < τ)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (x R₀ unit : ℝ)
    (herror : ∃ e : ℕ → ℝ, Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i, pathError (D n) (b n) γ (T-v i) (ball34 x R₀ unit) ζ C (e n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ n, ∀ H : Fin N → Set (Ω n), (∀ i, MeasurableSet[F n (v i)] (H i)) →
      let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
      let J := ball34 x R₀ unit
      (∫ ω, (hit H).indicator (fun _ => (1:ℝ)) ω *
          (gapProbability (X n) (Y n) T ω).real J *
          {z | (X n T z : Measure ℝ).real J ≤ ζ}.indicator (fun _ => (1:ℝ)) ω ∂Q) ≤
        (Real.exp 1*C)*ζ*τ^(-massPower α γ)*Q.real (hit H) + ε n := by
  exact biased_hit_low_mass (b:=b) adm hC hX hY hd hv hvt hT hζ hτ hδ x R₀ unit
    ((path_rate_iff (b:=b) hY hC hd hζ x R₀ unit).mpr herror)

/-- Optional continuous-test input via the exact L02 indicator transfer.
    The error and leading constant are unchanged at each fixed lag. -/
theorem biased_hit_low_mass_of_ramps
    (adm : RootAux.Admissible α γ) (hC : 0 ≤ C)
    (hX : ∀ n, SchemePath (D n) (b n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (u n))
    (hY : ∀ n, SchemePath (D n) (b n).scheme γ (ν n) (Y n) (w n))
    (hd : ∀ n, 0 < d n)
    (hv : Monotone v) (hvt : ∀ i, v i ≤ T) (hT : T ≤ 2)
    (hζ : 0 < ζ) (hτ : 0 < τ)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (x R₀ unit : ℝ)
    (e : ℕ → ℝ) (he : Tendsto (fun n => e n / d n) atTop (𝓝 0))
    (hramp : ∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j,
      Hit27.ShortError (ordinary (b:=b n) (hY n) (T-v i))
        (DotTakeover.IndicatorShort.ramp x ((3/4:ℝ)*R₀*Real.sqrt unit) ζ⁻¹ j)
        ((T-v i:ℝ≥0):ℝ) (massPower α γ) C (e n)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ n, ∀ H : Fin N → Set (Ω n), (∀ i, MeasurableSet[F n (v i)] (H i)) →
      let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
      let J := ball34 x R₀ unit
      (∫ ω, (hit H).indicator (fun _ => (1:ℝ)) ω *
          (gapProbability (X n) (Y n) T ω).real J *
          {z | (X n T z : Measure ℝ).real J ≤ ζ}.indicator (fun _ => (1:ℝ)) ω ∂Q) ≤
        (Real.exp 1*C)*ζ*τ^(-massPower α γ)*Q.real (hit H) + ε n := by
  apply biased_hit_low_mass (b:=b) adm hC hX hY hd hv hvt hT hζ hτ hδ x R₀ unit
  apply (uniform_errors_iff (b:=b) hY hC hd x R₀ unit).mpr
  refine ⟨e,he,?_⟩
  filter_upwards [hramp] with n hn
  exact (gridError_le_iff hC).mp
    (gridError_le_of_ramps hζ (ordinary_actual (b:=b n) (hY n)).probability hn.1 hn.2)

#print axioms path_rate_iff
#print axioms biased_hit_low_mass_original
#print axioms biased_hit_low_mass_of_ramps
end SHEG14.FirstHit.BallGrid
