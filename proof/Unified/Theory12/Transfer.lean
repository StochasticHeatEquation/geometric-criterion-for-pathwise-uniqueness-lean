import Unified.Theory12.Theorems
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The limiting implication for the two real observables at a fixed time.
The inputs from lattice-pass are stated explicitly. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
theorem fatou_bound {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hi : ∀ n, Integrable (F n) P) (hpos : ∀ n, 0 ≤ᵐ[P] F n)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hB : Tendsto B atTop (𝓝 b)) (hb : ∀ᶠ n in atTop, (∫ ω, F n ω ∂P) ≤ B n) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ b := by
  have hnn : 0 ≤ᵐ[P] f := by
    filter_upwards [hlim, ae_all_iff.mpr hpos] with ω hw hω
    exact ge_of_tendsto hw (Eventually.of_forall hω)
  have hmeas : AEStronglyMeasurable f P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) hlim
  let G (n : ℕ) (ω : Ω) := ENNReal.ofReal (F n ω)
  have hG (n : ℕ) : AEMeasurable (G n) P := (hi n).aemeasurable.ennreal_ofReal
  have hle : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ ω, liminf (fun n => G n ω) atTop ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with ω hw
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hw).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, G n ω ∂P) atTop := lintegral_liminf_le' hG
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [hb] with n hn
        unfold G
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hpos n)]
        exact ENNReal.ofReal_le_ofReal hn
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB).liminf_eq
  have hf : Integrable f P := ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have b0 : 0 ≤ b := by
    refine ge_of_tendsto hB ?_
    filter_upwards [hb] with n hn
    exact (integral_nonneg_of_ae (hpos n)).trans hn
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnn] at hle
  exact ⟨hf, (ENNReal.ofReal_le_ofReal_iff b0).mp hle⟩

/-- X is the ordered increment paired against g, V is the decreasing test of the
lower measure. The finite inequality is only required eventually. -/
theorem correlation_transfer (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t)
    (g : ℝ →ᵇ ℝ) {X V : ℕ → Ω → ℝ} {x v : Ω → ℝ} {C : ℝ}
    (hX : TendstoInMeasure P X atTop x) (hV : TendstoInMeasure P V atTop v)
    (hVm : ∀ n, AEStronglyMeasurable (V n) P)
    (hVb : ∀ n, ∀ᵐ ω ∂P, ‖V n ω‖ ≤ C)
    (hi : ∀ n, Integrable (fun ω => X n ω * V n ω) P)
    (hp : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω * V n ω)
    (hfin : ∀ᶠ n in atTop, (∫ ω, X n ω * V n ω ∂P) ≤
      factor n t ν g * ∫ ω, V n ω ∂P) :
    Integrable (fun ω => x ω * v ω) P ∧
    (∫ ω, x ω * v ω ∂P) ≤ (∫ y, ∫ z, heatKernel t (z-y) * g z ∂volume ∂ν) *
      ∫ ω, v ω ∂P := by
  obtain ⟨s, hs, hsx⟩ := hX.exists_seq_tendsto_ae
  obtain ⟨r, hr, hrv⟩ := (hV.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  have hsr := hs.tendsto_atTop.comp hr.tendsto_atTop
  have hvr : Tendsto (fun n => ∫ ω, V (s (r n)) ω ∂P) atTop (𝓝 (∫ ω, v ω ∂P)) :=
    tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun _ => hVm _)
      ⟨C, Eventually.of_forall fun _ => hVb _⟩ hrv
  refine fatou_bound (F := fun n ω => X (s (r n)) ω * V (s (r n)) ω)
    (fun _ => hi _) (fun _ => hp _) ?_
    (((factor_limit ν ht g).comp hsr).mul hvr) (hsr.eventually hfin)
  filter_upwards [hsx, hrv] with ω hx hv
  exact (hx.comp hr.tendsto_atTop).mul hv

end Unified.Theory12
