import Unified.Local16.BiasedBallGrid14
import Unified.DotTakeover.IndicatorShortTransfer

/- Fix the leading constant first. For all starts, increments and grid
   lags at once the set of nonnegative relative errors is closed. Its
   minimum is an error, and is bounded by each supplied uniform error.
   This does not assert a rate as the regularizations vanish. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Local16 Unified.Local16.Window05
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

open Unified.Laplace30

variable {N : ℕ} {v : Fin N → ℝ≥0} {T : ℝ≥0} {a C e : ℝ}
  {K : ℝ≥0 → Terminal} {f : ℝ → ℝ}

def errors (K : ℝ≥0 → Terminal) (v : Fin N → ℝ≥0) (T : ℝ≥0)
    (f : ℝ → ℝ) (a C : ℝ) : Set ℝ :=
  {ε | 0 ≤ ε ∧ ∀ i, Hit27.ShortError (K (T-v i)) f ((T-v i : ℝ≥0):ℝ) a C ε}

def gridError (K : ℝ≥0 → Terminal) (v : Fin N → ℝ≥0) (T : ℝ≥0)
    (f : ℝ → ℝ) (a C : ℝ) : ℝ := sInf (errors K v T f a C)

theorem errors_closed : IsClosed (errors K v T f a C) := by
  unfold errors Hit27.ShortError
  rw [ofPred_and]
  refine isClosed_Ici.inter ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun μ => isClosed_iInter fun ν => ?_
  exact isClosed_le continuous_const (continuous_const.mul (continuous_const.add continuous_id))

theorem errors_nonempty (hC : 0 ≤ C) : (errors K v T f a C).Nonempty := by
  refine ⟨1,zero_le_one,?_⟩
  intro i μ ν
  have h₁ := value_nn (K (T-v i)) f μ
  have h₂ := value_nn (K (T-v i)) f (μ+ν)
  have hp : 0 ≤ C * ((T-v i : ℝ≥0):ℝ)^(-a) * mass ν :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (mass_nonneg _)
  exact (sub_le_self _ h₂).trans (le_mul_of_one_le_right h₁ (le_add_of_nonneg_left hp))

theorem gridError_spec (hC : 0 ≤ C) :
    0 ≤ gridError K v T f a C ∧
    ∀ i, Hit27.ShortError (K (T-v i)) f ((T-v i : ℝ≥0):ℝ) a C (gridError K v T f a C) :=
  errors_closed.csInf_mem (errors_nonempty hC) ⟨0,fun _ h => h.1⟩

theorem gridError_le (he : 0 ≤ e)
    (h : ∀ i, Hit27.ShortError (K (T-v i)) f ((T-v i : ℝ≥0):ℝ) a C e) :
    gridError K v T f a C ≤ e :=
  csInf_le (s:=errors K v T f a C) ⟨0,fun _ h => h.1⟩ ⟨he,h⟩

theorem gridError_le_iff (hC : 0 ≤ C) :
    gridError K v T f a C ≤ e ↔
      0 ≤ e ∧ ∀ i, Hit27.ShortError (K (T-v i)) f ((T-v i : ℝ≥0):ℝ) a C e := by
  have hs := gridError_spec (K:=K) (v:=v) (T:=T) (f:=f) (a:=a) hC
  refine ⟨fun h => ⟨hs.1.trans h,?_⟩,fun h => gridError_le h.1 h.2⟩
  intro i μ ν
  exact (hs.2 i μ ν).trans (mul_le_mul_of_nonneg_left (by gcongr) (value_nn _ _ _))

/-- Exact equivalence with the manuscript's supplied uniform errors. This
   also permits a bound that begins only for sufficiently large n. -/
theorem gridError_tendsto_iff {Kₙ : ℕ → ℝ≥0 → Terminal} {d : ℕ → ℝ}
    (hC : 0 ≤ C) (hd : ∀ n, 0 < d n) :
    Tendsto (fun n => gridError (Kₙ n) v T f a C / d n) atTop (𝓝 0) ↔
      ∃ ε : ℕ → ℝ, Tendsto (fun n => ε n / d n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, 0 ≤ ε n ∧
          ∀ i, Hit27.ShortError (Kₙ n (T-v i)) f ((T-v i : ℝ≥0):ℝ) a C (ε n) := by
  constructor
  · intro h
    exact ⟨_,h,Eventually.of_forall fun _ => gridError_spec hC⟩
  · rintro ⟨ε,hε,hs⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg (gridError_spec hC).1 (hd n).le
    · filter_upwards [hs] with n hn
      exact div_le_div_of_nonneg_right (gridError_le hn.1 hn.2) (hd n).le

/-- The open-ball test is exact for arbitrary ζ > 0. Only this optional
   transfer uses continuous ramps, with the identical supplied error. -/
theorem gridError_le_of_ramps {x r ζ : ℝ} (hζ : 0 < ζ)
    (hp : ∀ t μ, IsProbabilityMeasure (K t μ)) (he : 0 ≤ e)
    (h : ∀ i j, Hit27.ShortError (K (T-v i))
      (DotTakeover.IndicatorShort.ramp x r ζ⁻¹ j) ((T-v i : ℝ≥0):ℝ) a C e) :
    gridError K v T (laplaceFunction (Metric.ball x r) ζ) a C ≤ e := by
  exact gridError_le he fun i =>
    DotTakeover.IndicatorShort.ball_short_of_uniform_ramps (hp _) x r (inv_nonneg.mpr hζ.le) (h i)

#print axioms gridError_spec
#print axioms gridError_le_iff
#print axioms gridError_tendsto_iff
#print axioms gridError_le_of_ramps
end SHEG14.FirstHit.BallGrid
