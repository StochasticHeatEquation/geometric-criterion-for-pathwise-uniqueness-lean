import Unified.Gaussian
import Unified.Local17.PhysicalHalf
import Unified.Local17.WeakBorel
import Unified.Local17.PinSHEClosedConditionalJumps

/-! A finite signed family defines an open set in the weak topology and
a measurable event for the actual zoom kernel. The empty family is allowed. -/
open MeasureTheory ProbabilityTheory Set Unified SheTheorem
open Unified.Local17.Physical
open scoped BoundedContinuousFunction

namespace SHEUnified.ZoomAccess

theorem test_read {g : ℝ → ℝ} (hg : Gaussian.IsTest g) :
    Continuous (fun η : FM => Gaussian.pair η g) ∧
    Measurable (fun η : FM => Gaussian.pair η g) := by
  obtain ⟨C, bound⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  let f := BoundedContinuousFunction.ofNormedAddCommGroup g hg.1.continuous C bound
  exact ⟨FiniteMeasure.continuous_integral f, G17Closed.Conditional.pairing_measurable f⟩

theorem heat_read {t : ℝ} (ht : 0 < t) :
    Continuous (fun η : FM => moment η t) ∧ Measurable (fun η : FM => moment η t) := by
  have bound (x : ℝ) : ‖heatKernel t x‖ ≤ heatKernel t 0 := by
    rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht x)]
    exact heatKernel_le_at_zero ht x
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (heatKernel t)
    (continuous_heatKernel ht) (heatKernel t 0) bound
  exact ⟨FiniteMeasure.continuous_integral f, moment_meas ht⟩

theorem test_event (K : Law) (k b : ℝ) (π : FM) {ι : Type*} [Finite ι]
    (g : ι → ℝ → ℝ) (ht : ∀ i, Gaussian.IsTest (g i))
    (ε : ℝ) (he : 0 < ε) (δ : ι → ℝ) (hd : ∀ i, 0 < δ i) :
    let O : Set FM := {η | |moment η 128 - moment π 128| < ε ∧
      ∀ i, |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i}
    π ∈ O ∧ IsOpen O ∧ MeasurableSet O ∧
    @Measurable FM ℝ (borel FM) inferInstance (fun μ => (full K k b μ).real O) := by
  intro O
  let H : Set FM := {η | |moment η 128 - moment π 128| < ε}
  let T (i : ι) : Set FM := {η | |Gaussian.pair η (g i) - Gaussian.pair π (g i)| < δ i}
  have eq : O = H ∩ ⋂ i, T i := by
    ext η
    simp only [O, H, T, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  have hπ : π ∈ O := by
    simp only [O, mem_ofPred_eq, sub_self, abs_zero]
    exact ⟨he, hd⟩
  obtain ⟨ch, mh⟩ := heat_read (show (0:ℝ) < 128 by norm_num)
  have op : IsOpen O := by
    rw [eq]
    have oh : IsOpen H := isOpen_lt (ch.sub continuous_const).abs continuous_const
    refine oh.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_lt ((test_read (ht i)).1.sub continuous_const).abs continuous_const
  have ms : MeasurableSet O := by
    rw [eq]
    have sh : MeasurableSet H :=
      measurableSet_lt (continuous_abs.measurable.comp (mh.sub measurable_const)) measurable_const
    refine sh.inter (MeasurableSet.iInter fun i => ?_)
    exact measurableSet_lt
      (continuous_abs.measurable.comp ((test_read (ht i)).2.sub measurable_const)) measurable_const
  exact ⟨hπ, op, ms, weak_measurable ((full K k b).measurable_coe ms).ennreal_toReal⟩

end SHEUnified.ZoomAccess
