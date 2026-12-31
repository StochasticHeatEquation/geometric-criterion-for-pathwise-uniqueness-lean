import Actual.Weak
import Weighted.Blocks
import Unified.TailJumpLocal
import Unified.ConvStableLinear

open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {a γ : ℝ}

/-- Local input for time integration. Take γ=1 and v=b(·,u) for either
coefficient in the finite scheme. There is no measure-valued solution here. -/
structure Inputs (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ : ℝ) (v : Paths.Field Ω) : Prop where
  nonneg : 0 ≤ γ
  predictable : Paths.PredictableField F.predictable v
  finite : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power v (a*γ) ω p ∂Clock.spaceTime T) < ∞

theorem inputs_coefficient {u : Paths.Field Ω} (h : Inputs P F a γ u)
    (ha : 0 < a) (hv : Paths.PredictableField F.predictable v)
    (hb : ∀ t ω y, (v t ω y : ℝ) ≤ (u t ω y : ℝ)^γ) : Inputs P F a 1 v := by
  refine ⟨zero_le_one,hv,?_⟩
  filter_upwards [h.finite] with ω hw T
  apply lt_of_le_of_lt (lintegral_mono ?_) (hw T)
  intro z
  unfold Clock.power
  rw [mul_one,mul_comm a γ,ENNReal.rpow_mul]
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) h.nonneg]
  exact ENNReal.ofReal_le_ofReal (hb _ _ _)

theorem flat_good (f : ℝ →ᵇ ℝ) : Good (fun z => f z.2) :=
  ⟨f.continuous.measurable.comp measurable_snd,‖f‖,fun _ => f.norm_coe_le_norm _⟩

theorem block_good (s t : ℝ≥0) (d : ℝ) (f : ℝ →ᵇ ℝ) : Good (block s t (fun x => d*f x)) := by
  refine ⟨?_,‖d‖ * ‖f‖,fun z => ?_⟩
  · have e : block s t (fun x => d*f x) =
        (Prod.fst ⁻¹' Ioc s t).indicator (fun z : ℝ≥0 × ℝ => d*f z.2) := by
      ext z
      by_cases h : z.1 ∈ Ioc s t <;> simp [block,h]
    rw [e]
    exact (measurable_const.mul (f.continuous.measurable.comp measurable_snd)).indicator
      (measurable_fst measurableSet_Ioc)
  · by_cases h : z.1 ∈ Ioc s t
    · rw [block,indicator_of_mem h,norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    · rw [block,indicator_of_notMem h,norm_zero]
      positivity

def rampAt (H : ℝ≥0 → Test → Ω → ℝ) (f : ℝ →ᵇ ℝ) (q : ℚ) :=
  ramps (H (Real.toNNReal q)) f q

theorem horizon_ibp (H : ℝ≥0 → Test → Ω → ℝ) (M : ℝ≥0 → Ω → ℝ) (f : ℝ →ᵇ ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t => M t ω) (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (blocks : ∀ T, ScalarBlocks P (H T) f (fun ω t => M (min T t) ω)) :
    TimeIBP P (fun ω t => M t.toNNReal ω) (rampAt H f) := by
  have hi (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => M s.toNNReal ω) (Ioc 0 (T:ℝ)) ∧
      (∫ s in Ioc (0:ℝ) T, M s.toNNReal ω) = H T (onTime T (ramp T f)) ω := by
    filter_upwards [grid_integral (blocks T) (hc.mono fun _ hw => Tail.cadlag_min hw T)
      (by simpa using h0) T] with ω hw
    have he : (fun s : ℝ => M (min T s.toNNReal) ω) =ᵐ[volume.restrict (Ioc 0 (T:ℝ))]
        (fun s : ℝ => M s.toNNReal ω) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    exact ⟨hw.1.congr he, (integral_congr_ae he.symm).trans hw.2⟩
  constructor
  · apply ae_all_iff.mpr
    intro n
    filter_upwards [hi n] with ω h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
    simpa using h.1
  · intro q hq
    filter_upwards [hi (Real.toNNReal q)] with ω h
    rw [intervalIntegral.integral_of_le hq.le]
    simpa only [rampAt,ramps,Real.coe_toNNReal _ hq.le] using h.2

end SHEClosed.Actual
namespace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}
/-- Bundle the actual driver so that its stochastic integral is unambiguous. -/
structure Multiplier (W : WhiteNoise P F) (γ : ℝ) (u : Paths.Field Ω) : Prop extends
    SHEClosed.Actual.Inputs P F 2 γ u
end Unified.Gaussian
