import Unified.Local16.ChargePaths
import Unified.Local16.MeshMean

/-! The tilted random charge is the predictable bracket of the
square-integrable compensated count under the terminal law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2) (w : Test a F)

theorem count_bracket (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let A := fun r => w.charge (c.kernel l u) (min r T)
    let L := fun r ω => w.count D (min r T) ω - A r ω
    IsProbabilityMeasure Q ∧ Martingale L F Q ∧ (∀ᵐ ω ∂Q, L 0 ω = 0) ∧
      (∀ t, MemLp (L t) 2 Q) ∧ (∀ ω, A 0 ω = 0) ∧
      Measurable[F.predictable] (fun p : ℝ≥0 × Ω => A p.1 p.2) ∧
      (∀ ω, Continuous (fun t => A t ω) ∧ Monotone (fun t => A t ω)) ∧
      Martingale (fun t ω => (L t ω)^2 - A t ω) F Q := by
  intro Q A L
  have hq : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  have hm : Martingale L F Q := c.count_martingale D hl hu hb w T
  have hp := c.kernel_pred l hu
  have hg := c.kernel_le hb
  let K := w.charge (c.kernel l u)
  let V := fun r ω => w.count D r ω - K r ω
  have h₀ : ∀ᵐ ω ∂Q, V 0 ω = 0 := by
    filter_upwards [(c.law_ae D hl hu hb T).mpr (w.count_zero D)] with ω hw
    simp [V,K,hw,w.charge_zero]
  have hi (r) (hr : r ≤ T) : Integrable (fun ω => (V r ω)^2) Q := by
    have h := (c.count_second D hl hu hb w (show 0 ≤ r from bot_le) hr
      (MeasurableSet.univ (α := Ω))).1
    rw [integrableOn_univ] at h
    apply h.congr
    filter_upwards [h₀] with ω hw
    change (V r ω - V 0 ω)^2 = _
    rw [hw,sub_zero]
  have h₂ (r) : MemLp (L r) 2 Q :=
    (memLp_two_iff_integrable_sq (hm.integrable r).aestronglyMeasurable).mpr
      (hi _ (min_le_right r T))
  refine ⟨hq,hm,by simpa [L,A,V,K] using h₀,h₂,?_,w.charge_predictable hp hg T,?_,?_⟩
  · intro ω
    simp [A,w.charge_zero]
  · intro ω
    exact ⟨(w.charge_continuous hp hg ω).comp (continuous_id.min continuous_const),
      fun _ _ h => w.charge_mono hp hg ω (min_le_min h le_rfl)⟩
  · have hk : Adapted F K := w.charge_adapted hp
    have hk' (r) : Integrable (K r) Q :=
      w.section_integrable (w.weight_simple hp hg).pred.measurable
        (w.weight_bound hg) (w.weight_support _) r Q
    have hy : Adapted F (fun r ω => (V r ω)^2 - K r ω) := fun r =>
      (((w.count_predictable D r).sub (hk r)).pow_const 2).sub (hk r)
    refine horizon_martingale hy (fun t ht => (hi t ht).sub (hk' t)) ?_
    intro s t hst ht B hB
    have hs := hst.trans ht
    have hj := mg_square hm (h₂ s) (h₂ t) hst hB
    simp only [L,A,min_eq_left hs,min_eq_left ht] at hj
    have hj' : (∫ ω in B, (V t ω)^2 ∂Q) - (∫ ω in B, (V s ω)^2 ∂Q) =
        ∫ ω in B, K t ω - K s ω ∂Q :=
      hj.symm.trans (c.count_second D hl hu hb w hst ht hB).2
    rw [integral_sub (hk' t).integrableOn (hk' s).integrableOn] at hj'
    rw [integral_sub (hi t ht).integrableOn (hk' t).integrableOn,
      integral_sub (hi s hs).integrableOn (hk' s).integrableOn]
    linarith

end Unified.Local16.Control
