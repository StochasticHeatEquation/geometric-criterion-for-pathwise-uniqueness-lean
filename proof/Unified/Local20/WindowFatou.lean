import Unified.Local20.WindowSmooth
import Unified.HolderStop

/-! A Fatou bound on the expected stopped heat profile. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Stable Mild HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
open MildKernel

omit [IsProbabilityMeasure P] in
theorem bound_fatou {V : ℕ → Ω → ℝ≥0∞} {v : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : ∀ n, AEMeasurable (V n) P) (hh : ∀ n, (∫⁻ ω, V n ω ∂P) ≤ c)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (v ω))) :
    (∫⁻ ω, v ω ∂P) ≤ c := by
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (u := atTop) hm).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hh))))
  filter_upwards [ht] with ω hw using hw.liminf_eq.ge

theorem smooth_bound (px : Stable.LocalSolution D γ μ X u)
    (hτ : Stopped F τ) (hf : (range τ).Countable) (ht : ∀ ω, τ ω ≤ T)
    {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (evolve (X (τ ω) ω) (r-τ ω) y) ∂P) ≤
      ENNReal.ofReal (evolve μ r y) := by
  obtain ⟨I,hi,_⟩ := px.smoothed T hr y
  let ρ := Regular.limitStop (fun _ => μ) u (a.val*γ)
  let σ := fun n => cap τ (ρ n)
  let f := fun n ω => evolve μ r y + I (σ n ω) ω
  have hb (n : ℕ) (ω) : σ n ω ≤ T := le_trans
    (WithTop.coe_le_coe.mp ((cap_eq _ _ ω).trans_le (min_le_right ..))) (ht ω)
  have hm (n) : Integrable (f n) P :=
    (integrable_const _).add (cut_center px (good_onTime hr y) hi hτ ht n).1
  refine bound_fatou (V := fun n ω => ENNReal.ofReal (f n ω))
    (fun n => (hm n).aemeasurable.ennreal_ofReal) ?_ ?_
  · intro n
    have hn : 0 ≤ᵐ[P] f n := smooth_positive px hr hi (hb n)
    rw [← ofReal_integral_eq_lintegral_ofReal (hm n) hn]
    have hc := cut_center px (good_onTime hr y) hi hτ ht n
    change ENNReal.ofReal (∫ ω, evolve μ r y + I (σ n ω) ω ∂P) ≤ _
    have hv : (∫ ω, I (σ n ω) ω ∂P) = 0 := hc.2
    rw [integral_add (integrable_const _) hc.1,hv,integral_const,probReal_univ,
      one_smul,add_zero]
  · have ha := zero_lt_one.trans a.property.1
    have hj := mul_nonneg ha.le ((one_div_pos.mpr ha).le.trans px.admissible.1)
    filter_upwards [Regular.limitStop_cover px.paths.predictable hj px.global_clock
      (fun _ => μ) T,smooth_countable px hr hi hf ht] with ω hw he
    obtain ⟨n,hn⟩ := hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with l hl
    have hs : σ l ω = τ ω := WithTop.coe_eq_coe.mp ((cap_eq _ _ ω).trans
      (min_eq_right ((WithTop.coe_le_coe.mpr (ht ω)).trans
        (hn.trans (Regular.limitStop_mono _ _ _ _ hl)))))
    simp only [f,hs,he]

end Unified.Local20.Window
#print axioms Unified.Local20.Window.smooth_bound
