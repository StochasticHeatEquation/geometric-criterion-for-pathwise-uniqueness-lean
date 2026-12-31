import DotBias6.WStageLimit
import DotBias6.WDrift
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


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}


variable {r : ℝ≥0} {G : Set Ω} {Q : Measure Ω} {R : Theory05.Walsh.Field Ω}

/-- Terminal conditional second moment at every bounded stopping time. -/
def WalshMoment (W : WhiteNoise P F) (Q : Measure Ω) (T : ℝ≥0)
    (R : Theory05.Walsh.Field Ω) : Prop :=
  ∀ {H : Theory05.Walsh.Field Ω} (p : PredictableField F H)
    (l : LocallySquareIntegrable P H) {r : ℝ≥0}, r ≤ T →
    ∀ {b : Ω → ℝ≥0}, (∀ ω s y, s ∉ Ioc r (b ω) → H s ω y = 0) →
    ∀ {a : ℝ}, 0 ≤ a → (∀ᵐ ω ∂Q, Tail.clock 2 r (b ω) R ω ≤ ENNReal.ofReal a) →
    ∀ {G : Set Ω}, MeasurableSet[F r] G → ∀ {τ : Ω → ℝ≥0},
    IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
    (∫⁻ ω in G, ENNReal.ofReal ((√2 * localIntegral W p l (τ ω) ω)^2) ∂Q) ≤
      (32 + 8 * ENNReal.ofReal a) * ∫⁻ ω in G, pathEnergy H T ω ∂Q

theorem walsh_moment (W : WhiteNoise P F) (hac : Q ≪ P)
    (hp : PredictableField F R)
    (hm : ∀ {H} (p : PredictableField F H) (l : LocallySquareIntegrable P H)
      {r : ℝ≥0}, r ≤ T → (∀ s ≤ r, ∀ ω y, H s ω y = 0) →
      ∀ {G : Set Ω}, MeasurableSet[F r] G → ∀ {τ : Ω → ℝ≥0},
      IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
      (∫⁻ ω in G, ENNReal.ofReal ((shiftedScalar W p l (whiteShiftField R) (τ ω) ω)^2) ∂Q)
        ≤ 8 * ∫⁻ ω in G, pathEnergy H T ω ∂Q) :
    WalshMoment W Q T R := by
  intro H p l r hr b hz a ha hA G hG τ hτ ht
  have hh := hm p l hr (fun s hs ω y => hz ω s y (fun h => hs.not_gt h.1)) hG hτ ht
  let f := fun ω => ENNReal.ofReal ((shiftedScalar W p l (whiteShiftField R) (τ ω) ω)^2)
  let g := fun ω => (8*ENNReal.ofReal a) * pathEnergy H T ω
  have hg : Measurable g :=
    measurable_const.mul ((p.measurable_pathEnergy T).mono (F.le T) le_rfl)
  refine le_trans (b := ∫⁻ ω in G, 4*f ω + g ω ∂Q) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae hA,ae_restrict_of_ae (hac.ae_le (l T))] with ω hω hf
    have hc := cov_stop_bound p hp (hz ω) (ht ω) hf ha hω
    have he : (√2 * localIntegral W p l (τ ω) ω)^2 ≤
        4*(shiftedScalar W p l (whiteShiftField R) (τ ω) ω)^2 +
        8*a*realEnergy H T ω := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
      unfold shiftedScalar
      nlinarith [sq_nonneg (localIntegral W p l (τ ω) ω - 2*cov H (whiteShiftField R) (τ ω) ω)]
    refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (show 0 ≤ 8*a*realEnergy H T ω from mul_nonneg (by positivity) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,
      realEnergy,ENNReal.ofReal_toReal hf]
    <;> rfl
  · rw [lintegral_add_right _ hg,lintegral_const_mul' _ _ (by norm_num)]
    unfold g
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    exact (add_le_add (mul_le_mul_right hh _) le_rfl).trans_eq (by ring)

theorem white_terminal_moment    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    WalshMoment W (Bias.law P (ratio X Y d) T) T (whiteRelative A ξ γ X Y u v) := by
  apply walsh_moment (R := whiteRelative A ξ γ X Y u v) W (withDensity_absolutelyContinuous _ _) (white_relative_pred hI.measurableSet hx hy)
  intro H p l r hr hz G hG τ hτ ht
  exact white_shifted_square hx hy ho hd he T p l hr hz hG hτ ht

#print axioms walsh_moment
#print axioms white_terminal_moment
end DotBias6
