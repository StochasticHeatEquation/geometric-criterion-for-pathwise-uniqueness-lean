import Unified.ResolveWalshMart
import Unified.RegularWhiteStop

/-! Fixed-time positivity suffices to bound all times in the compensated
exponential, since the local stochastic integral has continuous paths. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {H J : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)

theorem walsh_bound {D : Ω → ℝ} {T : ℝ≥0}
    (hp : ∀ t ≤ T, ∀ᵐ ω ∂P, 0 ≤ D ω + Real.sqrt 2 * localIntegral W h hl t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, walshValue W h hl D t ω ≤ 1 := by
  filter_upwards [ae_all_iff.mpr fun i => hp (min (denseSeq ℝ≥0 i) T) (min_le_right ..)]
    with ω hw t ht
  let f := fun r => D ω + Real.sqrt 2 * localIntegral W h hl (min r T) ω
  have hc : Continuous f := continuous_const.add (continuous_const.mul
    (((localIntegral_spec W h hl).1.1 ω).comp (continuous_id.min continuous_const)))
  have hs : IsClosed {r | 0 ≤ f r} := isClosed_le continuous_const hc
  have hu : 0 ≤ f t := closure_minimal (show range (denseSeq ℝ≥0) ⊆ {r | 0 ≤ f r} from
    by rintro _ ⟨i,rfl⟩; exact hw i) hs ((denseRange_denseSeq ℝ≥0) t)
  unfold f at hu
  rw [min_eq_left ht] at hu
  unfold walshValue WalshExp.logValue
  apply Real.exp_le_one_iff.mpr
  linarith [ENNReal.toReal_nonneg (a:=pathEnergy H t ω)]

theorem walsh_match (t : ℝ≥0) (hj : PredictableField F J)
    (hjl : LocallySquareIntegrable P J)
    (he : J = stopField (fun _ => (t:WithTop ℝ≥0)) H) :
    localIntegral W hj hjl t =ᵐ[P] localIntegral W h hl t := by
  subst J
  filter_upwards [Regular.white_stop W h hl t (isStoppingTime_const F t)] with ω hw
  exact (hw le_rfl).symm

end Unified.Gaussian
#print axioms Unified.Gaussian.walsh_bound
