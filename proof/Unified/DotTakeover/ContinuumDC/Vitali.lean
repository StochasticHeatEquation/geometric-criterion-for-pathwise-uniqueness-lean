import Unified.Theory12.Transfer
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Uniform integrability for bounded tests of the lower state.
The ordered increment is treated separately using the nonnegative Fatou bound. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {V : ℕ → Ω → ℝ} {Z : Ω → ℝ}

theorem bounded_ui (hm : ∀ n, AEStronglyMeasurable (V n) P)
    {C : ℝ} (hb : ∀ n ω, ‖V n ω‖ ≤ C) : UniformIntegrable V 1 P := by
  have hc : MemLp (fun _ : Ω => C) 1 P := memLp_const C
  have h : ∀ n, ∀ᵐ ω ∂P, ‖V n ω‖ ≤ ‖C‖ :=
    fun n => ae_of_all _ fun ω => (hb n ω).trans (le_abs_self C)
  constructor
  · refine (unifIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top hc).ae_mono hm ?_
    intro n
    filter_upwards [h n] with ω hw
    exact eNorm_le_iff_norm_le.mpr hw
  · refine lt_of_le_of_lt (iSup_le fun n => ?_) hc.eLpNorm_lt_top
    exact eLpNorm_mono_ae (hm n) (h n)

theorem test_mean (hm : ∀ n, AEStronglyMeasurable (V n) P)
    {C : ℝ} (hb : ∀ n ω, ‖V n ω‖ ≤ C)
    (ht : TendstoInMeasure P V atTop Z) :
    Integrable Z P ∧
    Tendsto (fun n => ∫ ω, V n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
  have hui := bounded_ui hm hb
  have hz := hui.memLp_of_tendstoInMeasure ht one_ne_zero
  have hL := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hm hz
    hui.unifIntegrable ht
  exact ⟨hz.integrable le_rfl, tendsto_integral_of_L1' Z (Eventually.of_forall fun n =>
    (hui.memLp one_ne_zero n).integrable le_rfl) hL⟩

theorem pass_limit {H : ℕ → Ω → ℝ} {K : Ω → ℝ} {D : ℕ → ℝ} {d : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (V n) P)
    {C : ℝ} (hb : ∀ n ω, ‖V n ω‖ ≤ C)
    (hv : TendstoInMeasure P V atTop Z) (hh : TendstoInMeasure P H atTop K)
    (hi : ∀ n, Integrable (H n) P) (hp : ∀ n, 0 ≤ᵐ[P] H n)
    (hd : Tendsto D atTop (𝓝 d))
    (hf : ∀ n, (∫ ω, H n ω ∂P) ≤ D n * ∫ ω, V n ω ∂P) :
    Integrable Z P ∧ Integrable K P ∧
    (∫ ω, K ω ∂P) ≤ d * ∫ ω, Z ω ∂P := by
  obtain ⟨hz, hmean⟩ := test_mean hm hb hv
  obtain ⟨s, hs, hlu⟩ := hh.exists_seq_tendsto_ae
  exact ⟨hz, fatou_bound (F := fun n => H (s n)) (fun n => hi _) (fun n => hp _) hlu
    ((hd.mul hmean).comp hs.tendsto_atTop) (Eventually.of_forall fun n => hf _)⟩

end Unified.Theory12.ContinuumDC
