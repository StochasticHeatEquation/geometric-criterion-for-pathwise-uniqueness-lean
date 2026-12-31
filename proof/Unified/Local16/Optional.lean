import Unified.Local16.Census
import Unified.Local16.Sampling
import Unified.BridgeLimitPath

/-! Optional projection over the original point measure. Every summand uses
the likelihood after the jump. No independence under the biased law is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F) (w : Test a F)

theorem sum_selected (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ f : ℝ≥0 → ℝ≥0∞, Measurable f →
      (∫⁻ p in w.chosen ω ∩ before T, f p.1 ∂D.N ω) =
        ∑' n : ℕ, (w.occurs D T n).indicator (fun x => f (w.nth D T n x)) ω := by
  filter_upwards [w.census_integer D T] with ω hw f hf
  let _ := hw.1
  rw [← lintegral_map hf measurable_fst]
  change (∫⁻ s, f s ∂w.census D T ω) = _
  rw [enumerate_eq (w.census_full D T ω) hw.2,lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  by_cases h : ω ∈ w.occurs D T n
  · rw [indicator_of_mem h,enumerate]
    change ((n+1 : ℕ) : ℝ≥0∞) ≤ w.census D T ω (Iic T) at h
    rw [ite_eq_left h,lintegral_dirac]
    rfl
  · rw [indicator_of_notMem h,enumerate]
    change ¬ ((n+1 : ℕ) : ℝ≥0∞) ≤ w.census D T ω (Iic T) at h
    rw [ite_eq_right h,lintegral_zero_measure]

variable [F.IsComplete P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

theorem optional (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hi : (∫⁻ ω, peak (size Z) T ω ∂P) < ∞) :
    (∫⁻ ω, D.N ω (w.chosen ω ∩ before T) ∂Bias.law P Z T) =
      ∫⁻ ω, ∫⁻ p in w.chosen ω ∩ before T, ENNReal.ofReal (Z p.1 ω) ∂D.N ω ∂P := by
  have hs (n : ℕ) := Bias.sample hm hn hc hi (w.nth_le D T n) (w.nth_event D T n)
  have hac : Bias.law P Z T ≪ P := withDensity_absolutelyContinuous _ _
  have he : (fun ω => D.N ω (w.chosen ω ∩ before T)) =ᵐ[Bias.law P Z T]
      (fun ω => ∑' n, (w.occurs D T n).indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    filter_upwards [(w.sum_selected D T).filter_mono hac.ae_le] with ω hw
    simpa using hw (fun _ => 1) measurable_const
  have hf : (fun ω => ∫⁻ p in w.chosen ω ∩ before T, ENNReal.ofReal (Z p.1 ω) ∂D.N ω)
      =ᵐ[P] (fun ω => ∑' n, (w.occurs D T n).indicator
        (fun x => ENNReal.ofReal (Z (w.nth D T n x) x)) ω) := by
    filter_upwards [w.sum_selected D T,hc] with ω hw hp
    have h := Unified.BridgeLimit.joint_of_right (I := fun t (_ : Unit) => Z t ω)
      (fun _ => measurable_const) (fun _ => hp.isRightContinuous)
    exact hw _ (h.comp (measurable_prodMk_right (y := ()))).ennreal_ofReal
  rw [lintegral_congr_ae he,lintegral_congr_ae hf,lintegral_tsum
    (fun n => (measurable_const.indicator (w.occurs_meas D T n)).aemeasurable),
    lintegral_tsum (fun n => (hs n).1)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator (w.occurs_meas D T n),lintegral_indicator (w.occurs_meas D T n),
    setLIntegral_const,one_mul]
  exact (hs n).2

end Unified.Local16.Test
