import Unified.Laplace30.VisitScale
import Unified.HolderDriversMoment
import Unified.RegularWhiteStop

/-! Quantitative estimate for a deterministic smooth reading of an
ordinary regularized solution, on each of the two original drivers. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16 Unified.Local16.RootAux
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

universe u
set_option maxHeartbeats 350000
variable {α γ : ℝ}

def scalarCost (α : ℝ) : ℝ≥0∞ :=
  if h : α ∈ Ioo (1:ℝ) 2 then Regular.jumpConstant ⟨α,h⟩ 1
  else ENNReal.ofReal (Tail.gaussConst 1)

theorem scalarCost_fin (α : ℝ) : scalarCost α ≠ ∞ := by
  unfold scalarCost
  split
  · exact (Regular.jumpConstant_finite _ _).ne
  · exact ENNReal.ofReal_ne_top

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {c : Scheme α} {μ : State}
    {X : Paths.Process Ω} {u b : Paths.Field Ω}

theorem noise_L1 (hp : Paths.PredictableField F.predictable b)
    (eq : OriginalTerminal d μ X b) {f : ℝ →ᵇ ℝ} (hf : Gaussian.IsTest f) :
    (∫⁻ ω, ENNReal.ofReal |Gaussian.pair (X 1 ω) f - Gaussian.pair μ (Mild.heat f 1)| ∂P) ≤
      scalarCost α * ∫⁻ ω, Tail.clock α 0 1
        (Gaussian.integrand 1 b (Mild.backward 1 1 f)) ω ^ (1/α:ℝ) ∂P := by
  cases d with
  | white W =>
    change RegularizedBounds.WhiteTerminal W μ X b at eq
    obtain ⟨p,l,he⟩ := eq 1 zero_lt_one f (Or.inr hf)
    have h := Regular.white_moment W p l 1 (q:=1) le_rfl
    simp only [ENNReal.rpow_one] at h
    rw [scalarCost,dite_eq_right (by simp)]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [he] with ω hw
    rw [hw]
    exact congrArg (fun z : ℝ => ENNReal.ofReal |z|) (add_sub_cancel_left
      (Gaussian.pair μ (Mild.heat f 1)) (Real.sqrt 2 * localIntegral W p l 1 ω))
  | @marked δ D =>
    change RegularizedBounds.JumpTerminal D μ X b at eq
    obtain ⟨I,hi,he⟩ := eq 1 zero_lt_one f (Or.inr hf)
    have mg := (Mild.backward_good 1 1 f).1
    let τ : Ω → WithTop ℝ≥0 := fun _ => ((1 : ℝ≥0) : WithTop ℝ≥0)
    have ht : IsStoppingTime F τ := isStoppingTime_const F 1
    obtain ⟨J,hj,hij⟩ := Regular.jump_stop hp mg hi 1 ht
    have h := Regular.jump_clock_moment
      ((Gaussian.predictable_integrand hp 1 mg).stopField ht) hj
      (q:=1) le_rfl δ.property.1
    have e : stopField τ (Gaussian.integrand 1 b (Mild.backward 1 1 f)) =
        Gaussian.integrand 1 b (Mild.backward 1 1 f) := by
      funext s ω y
      by_cases hs : s ∈ Ioc 0 (1:ℝ≥0)
      · exact ite_eq_left ⟨hs.1, WithTop.coe_le_coe.mpr hs.2⟩
      · unfold stopField
        split <;> simp [Gaussian.integrand,Mild.backward,Mild.onTime,hs]
    simp only [ENNReal.rpow_one,e] at h
    rw [scalarCost,dite_eq_left δ.property]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [he] with ω hw
    rw [hw,NNReal.coe_one,add_sub_cancel_left,hij ω le_rfl]

def errorCost (α γ : ℝ) (f : ℝ →ᵇ ℝ) :=
  scalarCost α * (ENNReal.ofReal ‖f‖ * rootScale α γ)

theorem errorCost_fin (ok : Admissible α γ) (f : ℝ →ᵇ ℝ) : errorCost α γ f ≠ ∞ :=
  ENNReal.mul_ne_top (scalarCost_fin _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (rootScale_fin ok))

theorem fluctuation (ok : Admissible α γ) (q : SchemePath d c γ μ X u)
    (hA : 1 ≤ μ.toMeasure univ) {f : ℝ →ᵇ ℝ} (hf : Gaussian.IsTest f) :
    (∫⁻ ω, ENNReal.ofReal |Gaussian.pair (X 1 ω) f - Gaussian.pair μ (Mild.heat f 1)| ∂P) ≤
      errorCost α γ f * (μ.toMeasure univ) ^ γ := by
  have hp := amplitude_pred c γ (scheme_data q).predictable
  have eq := (regularized_bounds q (le_refl μ.mass)).2
  refine (noise_L1 (d:=d) hp eq hf).trans ?_
  rw [errorCost,mul_assoc,mul_assoc]
  apply mul_le_mul_right
  refine (lintegral_mono (fun ω => RegularizedBounds.scalar_bound hp
    (Mild.backward_bound 1 1 f) (zero_lt_one.trans ok.lower) ω 1)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (path_root ok q hA) _

end Unified.Laplace30.Coarse.FirstVisit
