import DotBias6.WhiteFinite
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}

def whiteClock (A : Set ℝ) (ξ γ : ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (T t : ℝ≥0) (ω : Ω) :=
  realEnergy (whiteRelative A ξ γ X Y u v) (min t T) ω

def whiteLog (A : Set ℝ) (ξ γ d : ℝ) (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (T t : ℝ≥0) (ω : Ω) :=
  log (ratio X Y d (min t T) ω) - whiteClock A ξ γ X Y u v T t ω

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem white_shift_energy {R : Theory05.Walsh.Field Ω} (hp : PredictableField F R)
    (t : ℝ≥0) (ω : Ω) :
    realEnergy (whiteShiftField R) t ω = 2 * realEnergy R t ω := by
  have hp' : PredictableField F (whiteShiftField R) := measurable_const.mul hp
  change energy (whiteShiftField R) t ω = 2 * energy R t ω
  rw [energy_eq hp',energy_eq hp,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [readAt,whiteShiftField,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem white_clock_actual
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := whiteRelative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    PredictableField F R ∧ (∀ t ω y, 0 ≤ R t ω y) ∧
    (∀ᵐ ω ∂Q, ∀ t, pathEnergy R (min t T) ω ≠ ∞) ∧
    (∀ t ω, 0 ≤ B t ω) ∧
    (∀ t ≤ T, ∀ ω, log (Z t ω) = L t ω + 1 * B t ω) ∧
    (∀ t ω, realEnergy (whiteShiftField R) (min t T) ω = 2 * B t ω) ∧
    (∀ H t ω, √2 * cov H (whiteShiftField R) (min t T) ω = 2 * cov H R (min t T) ω) := by
  intro R Z Q B L
  obtain ⟨hp,hn,hf⟩ := white_relative_finite hx hy ho hd he T
  refine ⟨hp,hn,?_,fun _ _ => ENNReal.toReal_nonneg,?_,
    fun _ _ => white_shift_energy hp _ _,fun _ _ _ => shift_normalization _ _ _ _⟩
  · filter_upwards [hf] with ω h t
    exact ne_top_of_le_ne_top h (pathEnergy_mono _ _ (min_le_right t T))
  · intro t ht ω
    simp only [L,whiteLog,B,Z,min_eq_left ht,one_mul,sub_add_cancel]

#check @white_clock_actual
#print axioms white_clock_actual
#print axioms white_shift_energy
end DotBias6
