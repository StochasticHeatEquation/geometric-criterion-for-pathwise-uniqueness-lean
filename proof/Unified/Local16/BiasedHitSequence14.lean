import Unified.Local16.BiasedHitFinite14

/- Original biased-hit-low-mass-proof, V8. The error is relative to F
   and is taken uniformly in all finite starts, increments and grid lags.
   The grid can be empty. The probability spaces and adapted events may
   vary with n. No rate for vanishing regularization is asserted here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Local16 Unified.Local16.Window05
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable


def ball34 (x R₀ unit : ℝ) : Set ℝ :=
  Metric.ball x ((3/4:ℝ)*R₀*Real.sqrt unit)

theorem ball34_open (x R₀ unit : ℝ) :
    ball34 x R₀ unit = Ioo (x - (3/4:ℝ)*R₀*Real.sqrt unit)
      (x + (3/4:ℝ)*R₀*Real.sqrt unit) := by
  rw [ball34,Real.ball_eq_Ioo]

variable {α γ : ℝ}
  {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {F : ∀ n, Filtration ℝ≥0 (m n)}
  [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
  {D : ∀ n, ClockRoot.Driver (P n) (F n) α} {b : ℕ → Strong.Fixed α}
  {X Y : ∀ n, Paths.Process (Ω n)} {u w : ∀ n, Paths.Field (Ω n)}
  {ν : ℕ → FiniteMeasure ℝ} {π₀ : ℕ → ProbabilityMeasure ℝ} {d : ℕ → ℝ}
  {N : ℕ} {v : Fin N → ℝ≥0} {T : ℝ≥0} {ζ τ C : ℝ}

/-- Uniform oₙ(m) for the exact original short-Laplace test, with a
    prescribed constant. This is equivalent to using the least grid error. -/
theorem uniform_errors_iff
    (hY : ∀ n, SchemePath (D n) (b n).scheme γ (ν n) (Y n) (w n))
    (hC : 0 ≤ C) (hd : ∀ n, 0 < d n) (x R₀ unit : ℝ) :
    Tendsto (fun n => gridError (ordinary (b:=b n) (hY n)) v T
      (laplaceFunction (ball34 x R₀ unit) ζ) (massPower α γ) C / d n) atTop (𝓝 0) ↔
      ∃ e : ℕ → ℝ, Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i,
          Hit27.ShortError (ordinary (b:=b n) (hY n) (T-v i))
            (laplaceFunction (ball34 x R₀ unit) ζ) ((T-v i:ℝ≥0):ℝ)
            (massPower α γ) C (e n) :=
  gridError_tendsto_iff hC hd

/-- The additive-error hypothesis of the original statement is the sole
    asymptotic input. One remainder works for all adapted choices of H.
    The leading constant is e times the supplied short-Laplace constant. -/
theorem biased_hit_low_mass
    (adm : RootAux.Admissible α γ) (hC : 0 ≤ C)
    (hX : ∀ n, SchemePath (D n) (b n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (u n))
    (hY : ∀ n, SchemePath (D n) (b n).scheme γ (ν n) (Y n) (w n))
    (hd : ∀ n, 0 < d n)
    (hv : Monotone v) (hvt : ∀ i, v i ≤ T) (hT : T ≤ 2)
    (hζ : 0 < ζ) (hτ : 0 < τ)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (x R₀ unit : ℝ)
    (herror : Tendsto (fun n => gridError (ordinary (b:=b n) (hY n)) v T
      (laplaceFunction (ball34 x R₀ unit) ζ) (massPower α γ) C / d n) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ n, ∀ H : Fin N → Set (Ω n), (∀ i, MeasurableSet[F n (v i)] (H i)) →
      let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
      let J := ball34 x R₀ unit
      (∫ ω, (hit H).indicator (fun _ => (1:ℝ)) ω *
          (gapProbability (X n) (Y n) T ω).real J *
          {z | (X n T z : Measure ℝ).real J ≤ ζ}.indicator (fun _ => (1:ℝ)) ω ∂Q) ≤
        (Real.exp 1*C)*ζ*τ^(-massPower α γ)*Q.real (hit H) + ε n := by
  let e (n : ℕ) := gridError (ordinary (b:=b n) (hY n)) v T
    (laplaceFunction (ball34 x R₀ unit) ζ) (massPower α γ) C
  refine ⟨fun n => Real.exp 1*ζ*(e n/d n),?_,low_error_vanish herror ζ,?_⟩
  · intro n
    have he : 0 ≤ e n := (gridError_spec hC).1
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg 1) hζ.le) (div_nonneg he (hd n).le)
  intro n H hH
  exact biased_hit_low_mass_finite (b:=b n) (J:=ball34 x R₀ unit) adm (hX n) (hY n)
    (hd n) hζ hτ hC hv hH hvt hδ hT Metric.isOpen_ball.measurableSet

/-- Direct use of the prescribed ordinary errors on the original grid.
    There is no need to compute the least error or to replace the supplied
    sequence. This version exposes the exact finite remainder. -/
theorem biased_hit_low_mass_supplied
    (adm : RootAux.Admissible α γ) (hC : 0 ≤ C)
    (hX : ∀ n, SchemePath (D n) (b n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (u n))
    (hY : ∀ n, SchemePath (D n) (b n).scheme γ (ν n) (Y n) (w n))
    (hd : ∀ n, 0 < d n)
    (hv : Monotone v) (hvt : ∀ i, v i ≤ T) (hT : T ≤ 2)
    (hζ : 0 < ζ) (hτ : 0 < τ)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ)
    (x R₀ unit : ℝ)
    (e : ℕ → ℝ) (he : Tendsto (fun n => e n / d n) atTop (𝓝 0))
    (hshort : ∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i,
      Hit27.ShortError (ordinary (b:=b n) (hY n) (T-v i))
        (laplaceFunction (ball34 x R₀ unit) ζ) ((T-v i:ℝ≥0):ℝ)
        (massPower α γ) C (e n)) :
    Tendsto (fun n => Real.exp 1*ζ*(e n/d n)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ H : Fin N → Set (Ω n), (∀ i, MeasurableSet[F n (v i)] (H i)) →
      let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
      (∫ ω, observed (X n) (Y n) T (ball34 x R₀ unit) ζ H ω ∂Q) ≤
        (Real.exp 1*C)*ζ*τ^(-massPower α γ)*Q.real (hit H) + Real.exp 1*ζ*(e n/d n) := by
  refine ⟨low_error_vanish he ζ,?_⟩
  filter_upwards [hshort] with n hn
  intro H hH
  exact biased_hit_low_mass_real (b:=b n) (J:=ball34 x R₀ unit) adm (hX n) (hY n)
    (hd n) hζ hτ hC hn.1 hv hH hvt hδ hT Metric.isOpen_ball.measurableSet hn.2

#print axioms ball34_open
#print axioms uniform_errors_iff
#print axioms biased_hit_low_mass
#print axioms biased_hit_low_mass_supplied
end SHEG14.FirstHit.BallGrid
