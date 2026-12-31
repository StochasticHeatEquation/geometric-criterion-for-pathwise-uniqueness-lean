import Unified.Local16.UniformClockRootKernel
import Unified.ConvMild

/- The only stochastic inputs are the two original drivers. A realization
   retains the same integrator and the same probability space after stopping. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
universe u₁
namespace Unified.Local16.ClockRoot
open RootAux

variable {Ω : Type u₁} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {a γ : ℝ} {T : ℝ≥0} {v : Paths.Field Ω}
    {m : ℝ≥0∞} {M : ℝ≥0} {μ : FiniteMeasure ℝ}
    {N : ℝ≥0 → Ω → Conv.Space} {H : ℝ≥0 → Ω → ℝ → Conv.Space}

inductive Driver (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) :
    ℝ → Type u₁ where
  | white (W : WhiteNoise P F) : Driver P F 2
  | marked {δ : Stable.Index} (D : Stable.MarkedPRM δ P F) : Driver P F δ.val

def factor (a : ℝ) : ℝ≥0∞ :=
  if h : a ∈ Ioo (1:ℝ) 2 then
    ENNReal.ofReal (Tail.stableConst (Stable.finiteConstant ⟨a,h⟩).toReal a 1)
  else ENNReal.ofReal (Tail.gaussConst 1)

theorem factor_fin (a : ℝ) : factor a ≠ ∞ := by
  unfold factor
  split <;> exact ENNReal.ofReal_ne_top

def rate (T : ℝ≥0) (a : ℝ) := factor a * heatRadius T
theorem rate_fin (T : ℝ≥0) (a : ℝ) : rate T a ≠ ∞ :=
  ENNReal.mul_ne_top (factor_fin _) (radius_fin _)

/-- A single number fixed before the level, space, driver, initial datum,
    regularization parameters, solution, or choice of version. -/
def constant (T : ℝ≥0) (a γ : ℝ) (M : ℝ≥0) : ℝ≥0∞ := bound T a γ M (rate T a)
theorem constant_fin (h : Admissible a γ) (T M : ℝ≥0) : constant T a γ M ≠ ∞ :=
  bound_fin h (rate_fin _ _)

omit [IsProbabilityMeasure P] in
theorem terminal_le (T : ℝ≥0) (h : ∀ᵐ ω ∂P, ∀ t ≤ (0 : ℝ≥0), N t ω = 0) :
    ∀ᵐ ω ∂P, ‖N T ω‖ₑ ≤ Tail.maximum 0 T N ω := by
  filter_upwards [h] with ω hw
  exact le_iSup₂_of_le (T : ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from ⟨T.2,le_rfl⟩)
    (by simp [hw 0 le_rfl])

variable [F.IsRightContinuous] [F.IsComplete P]
    {ι : Type*} {b : HilbertBasis ι ℝ Conv.Space}

def Driver.Integral (d : Driver P F a) (b : HilbertBasis ι ℝ Conv.Space)
    (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → Conv.Space) (N : ℝ≥0 → Ω → Conv.Space) : Prop :=
  match d with
  | .white W => ∃ (hp : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T H ω ≠ ∞),
      Tail.Walsh W b hp hf N
  | .marked D => Tail.Jump b D H 0 T univ N

theorem realize (d : Driver P F a) (hp : Tail.Pred F H)
    (hf : ∀ᵐ ω ∂P, Tail.clock a 0 T H ω ≠ ∞) :
    ∃ N, d.Integral Conv.basis T H N := by
  cases d with
  | white W =>
    obtain ⟨N,j⟩ := Tail.walsh_exists Conv.basis W hp hf
    exact ⟨N,hp,hf,j⟩
  | marked D => exact Tail.jump_exists Conv.basis D hp MeasurableSet.univ hf

theorem adapted {d : Driver P F a} (j : d.Integral b T H N) : Adapted F N := by
  cases d with
  | white W => obtain ⟨_,_,j⟩ := j; exact j.1
  | marked D => exact j.1

theorem first_moment {d : Driver P F a} (hp : Tail.Pred F H)
    (j : d.Integral Conv.basis T H N) :
    (∫⁻ ω, ‖N T ω‖ₑ ∂P) ≤ factor a * ∫⁻ ω, Tail.clock a 0 T H ω ^ (1/a:ℝ) ∂P := by
  cases d with
  | white W =>
    obtain ⟨_,_,j⟩ := j
    have h := j.gaussian_maximal_clock (G:=univ) MeasurableSet.univ (q:=1) le_rfl
    simp only [Measure.restrict_univ,ENNReal.rpow_one] at h
    rw [factor, dite_eq_right (by simp)]
    exact (lintegral_mono_ae (terminal_le T j.zero)).trans h
  | @marked δ D =>
    change Tail.Jump Conv.basis D H 0 T univ N at j
    have h := j.moment hp MeasurableSet.univ (G:=univ) MeasurableSet.univ (q:=1) le_rfl δ.property.1
    simp only [Measure.restrict_univ,ENNReal.rpow_one] at h
    rw [factor, dite_eq_left δ.property]
    exact (lintegral_mono_ae (terminal_le T j.zero)).trans h

theorem linear_bound {d : Driver P F a} (ha : 0 < a)
    (hv : Paths.PredictableField F.predictable v)
    (j : d.Integral Conv.basis T (input T a v m) N) :
    R P (U T μ N) ≤ heatRadius T * μ.toMeasure univ + rate T a * Y P T a v m := by
  refine (triangle μ N T).trans (add_le_add le_rfl ((first_moment (input_pred hv) j).trans ?_))
  rw [rate,mul_assoc,Y,← lintegral_const_mul' _ _ (radius_fin T)]
  exact mul_le_mul_right (lintegral_mono (stopped_root ha hv)) _

end Unified.Local16.ClockRoot
