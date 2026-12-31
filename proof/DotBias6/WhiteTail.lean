import DotBias6.WhiteClock
import DotBias6.ClockProjection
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


/-- This exponential moment is an open requirement, not an additional input to
the original mass-change statement. The constant in the tail is 1/2. -/
def WhiteExponential (Q : Measure Ω) (F : Filtration ℝ≥0 m)
    (L B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ E : Set Ω, MeasurableSet[F s] E →
    (∫⁻ ω in E, ENNReal.ofReal
      (exp (-(L t ω - L s ω) / 2 - (B t ω - B s ω) / 4)) ∂Q) ≤ Q E

def WhiteTail (Q : Measure Ω) (F : Filtration ℝ≥0 m)
    (L B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Prop :=
  ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ E : Set Ω, MeasurableSet[F s] E →
    ∀ z : ℝ, Q (E ∩ {ω | z < -(L t ω - L s ω) - (1/2)*(B t ω - B s ω)}) ≤
      ENNReal.ofReal (exp (-(1/2)*z)) * Q E

theorem white_tail_of_exponential {Q : Measure Ω} {L B : ℝ≥0 → Ω → ℝ}
    (hL : ∀ t, Measurable (L t)) (hB : ∀ t, Measurable (B t))
    (h : WhiteExponential Q F L B T) : WhiteTail Q F L B T := by
  intro s t hst ht E hE z
  let V := fun ω => -(L t ω - L s ω) - (1/2)*(B t ω - B s ω)
  let A := {ω | z < V ω}
  let U := fun ω => ENNReal.ofReal (exp (-(L t ω - L s ω)/2 - (B t ω - B s ω)/4))
  have ha : MeasurableSet E := F.le _ _ hE
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((hL t).sub (hL s)).neg.sub (measurable_const.mul ((hB t).sub (hB s))))
  let k := ENNReal.ofReal (exp (-(1/2)*z))
  have hb : ∀ ω ∈ E ∩ A, 1 ≤ k * U ω := by
    intro ω hw
    have hw' : z < -(L t ω - L s ω) - (1/2)*(B t ω - B s ω) := hw.2
    unfold k U
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,ENNReal.one_le_ofReal]
    exact Real.one_le_exp_iff.mpr (by linarith)
  calc
    Q (E ∩ A) = ∫⁻ _ in E ∩ A, (1 : ℝ≥0∞) ∂Q := by simp
    _ ≤ ∫⁻ ω in E ∩ A, k * U ω ∂Q := by
      exact lintegral_mono_ae ((ae_restrict_mem (ha.inter hA)).mono hb)
    _ ≤ ∫⁻ ω in E, k * U ω ∂Q := lintegral_mono' (Measure.restrict_mono_set _ inter_subset_left) le_rfl
    _ ≤ k * Q E := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (h s t hst ht E hE) _

theorem white_clock_transfer
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) {τ : Ω → WithTop ℝ≥0}
    (hs : IsStoppingTime F τ) (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    let Z := ratio X Y d
    let R := whiteRelative A ξ γ X Y u v
    (∫⁻ ω, stoppedValue (pathEnergy R) τ ω ∂Bias.law P Z T) =
      ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) T, ENNReal.ofReal (Z s.toNNReal ω) *
        spatialEnergy (stopField τ R) ω s) ∂P := by
  obtain ⟨hm,hn,h0,_,hc⟩ := white_ratio hx hy ho hd he
  exact stopped_clock_project hm hn h0 hc (white_relative_pred hI.measurableSet hx hy) hs ht

theorem white_tail_conditional
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    WhiteExponential Q F L B T → WhiteTail Q F L B T := by
  intro Z Q B L h
  have hp := (white_clock_actual hx hy ho hd he T).1
  have hm := (white_ratio hx hy ho hd he).1
  have hb (t) : Measurable (B t) :=
    ((hp.measurable_pathEnergy (min t T)).mono (F.le _) le_rfl).ennreal_toReal
  exact white_tail_of_exponential (fun t =>
    (((hm.1 (min t T)).measurable.mono (F.le _) le_rfl).log.sub (hb t))) hb h

#check @white_tail_conditional
#print axioms white_tail_conditional
#check @white_tail_of_exponential
#print axioms white_tail_of_exponential
#check @white_clock_transfer
#print axioms white_clock_transfer
end DotBias6
