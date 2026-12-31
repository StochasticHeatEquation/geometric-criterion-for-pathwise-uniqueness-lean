import Unified.Local16.HeatWindowRate

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {m₀ : ℝ}


theorem Profile.window_dom (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (hu : Paths.PredictableField F.predictable u)
    (ω : Ω) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T)
    (hp : ∀ k : ℝ → ℝ, pair (X s.toNNReal ω) k = ∫ x, k x * (u s.toNNReal ω x : ℝ)) :
    ‖1/2 * pair (X s.toNNReal ω) (Mild.spaceDeriv (c.expTest g) s)‖ ≤
      (jetCost c.K L b * c.δ) * (-c.testedRate X u (c.backward d) (c.backwardDt d) ω s) := by
  obtain ⟨hi,he⟩ := c.windowRate_pair hd hT hδ hu ω hs hp
  have ht : s ∈ Icc 0 c.δ := ⟨hs.1.le,hs.2.trans hδ⟩
  have hm := jetCost_nn c.K h.Lnn h.bnn
  rw [← he,pair,pair]
  have hj := hi.const_mul (-(2 * jetCost c.K L b * c.δ))
  have hw := norm_integral_le_of_norm_le (f := Mild.spaceDeriv (c.expTest g) s) hj
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      refine (le_add_of_nonneg_left (by positivity)).trans ((h.jet ht x).trans ?_)
      apply (mul_le_mul_of_nonneg_left ((Weighted.third_weight hd hs.1.le
        (hs.2.trans hT.le) x).trans (mul_le_mul_of_nonneg_left
          (c.windowRate_le d ht (u s.toNNReal ω) x) (by norm_num))) hm).trans_eq
      ring)
  rw [integral_const_mul] at hw
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith

theorem backward_initial (c : Control a) (hd : 16 ≤ d)
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    pair μ (c.backward d 0) ≤ Real.exp c.K * (2 * m₀) := by
  have hw : c.window 0 = Real.exp c.K := by simp [window,phase]
  have he : pair μ (c.backward d 0) = Real.exp c.K * HeatStart.evolve μ (d/2) 0 := by
    simp only [pair,backward,hw,integral_const_mul,HeatStart.evolve,MildKernel.φ,sub_zero]
  rw [he]
  exact mul_le_mul_of_nonneg_left ((Weighted.heat_half μ (by linarith : 0 < d)).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) (Real.exp_pos _).le

theorem Profile.window_path (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) = c.δ) (hu : Paths.PredictableField F.predictable u)
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) (ω : Ω)
    (hp : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ k : ℝ → ℝ,
      pair (X s.toNNReal ω) k = ∫ x, k x * (u s.toNNReal ω x : ℝ))
    (hi : IntegrableOn (c.testedRate X u (c.backward d) (c.backwardDt d) ω) (Ioc (0:ℝ) T) volume)
    {z : ℝ} (he : pair (X T ω) (c.backward d T) = pair μ (c.backward d 0) +
      (∫ s in Ioc (0:ℝ) T, c.testedRate X u (c.backward d) (c.backwardDt d) ω s) + z) :
    c.heatLoss X g T ω ≤ ENNReal.ofReal (jetCost c.K L b * c.δ) *
      (ENNReal.ofReal (Real.exp c.K * (2*m₀)) + ‖z‖ₑ) := by
  have hz : c.backward d T = fun _ => 0 := by
    funext x
    simp [backward,window,phase,hδ,c.duration.ne']
  rw [hz,show pair (X T ω) (fun _ => 0) = 0 by simp [pair]] at he
  have hj := (Integrable.neg hi).const_mul (jetCost c.K L b * c.δ)
  simp only [Pi.neg_apply] at hj
  have hv := hp.and (ae_restrict_mem measurableSet_Ioc)
  have hu' := hv.mono fun s hs => h.window_dom hd hT hδ.le hu ω hs.2 hs.1
  have ht := c.duration
  have hk := jetCost_nn c.K h.Lnn h.bnn
  apply le_trans (lintegral_mono_ae (hu'.mono fun s hs =>
    (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal hs)))
  rw [← ofReal_integral_eq_lintegral_ofReal hj (hu'.mono fun _ hs => (norm_nonneg _).trans hs),
    integral_const_mul,integral_neg,ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_right
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (show -(∫ s in Ioc (0:ℝ) T,
    c.testedRate X u (c.backward d) (c.backwardDt d) ω s) ≤ Real.exp c.K * (2*m₀) + |z| by
    linarith [c.backward_initial hd hm,le_abs_self z])).trans ENNReal.ofReal_add_le

end Unified.Local16.Control
