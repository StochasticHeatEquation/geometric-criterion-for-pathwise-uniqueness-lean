import L13Mask

/- Pointwise convergence of observations plus contraction on the
   restricted input gives strong convergence in spatial L². -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
set_option maxHeartbeats 750000

open OrderChain.Rank (H)
variable {D : Domain} {s t : ℕ → ℝ≥0} {r : ℝ≥0}

lemma smooth_inner (hD : ValidDomain D) (h : ∀ n, s n < t n)
    (hs : Tendsto s atTop (𝓝 r)) (ht : Tendsto t atTop (𝓝 r)) {x : H} (hx : x ∈ Smooth.smooth) :
    Tendsto (fun n => ⟪op hD (s n) (t n) x,mask D x⟫) atTop (𝓝 (‖mask D x‖ ^ 2)) := by
  obtain ⟨f,hf,hc,hf'⟩ := hx
  have hu := hf'.continuous
  obtain ⟨C,hC⟩ := hu.bounded_above_of_compact_support hc
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hpos (n) := sub_pos.mpr (NNReal.coe_lt_coe.mpr (h n))
  let v := fun n => op hD (s n) (t n) x
  have hv (n) : ∀ᵐ y ∂volume, v n y =
      ∫ z, analyticKernel D ((t n:ℝ)-s n) y z * f z := by
    filter_upwards [formula hD (h n) x] with y hy
    refine Eq.trans hy (integral_congr_ae ?_)
    filter_upwards [hf] with z hz
    rw [hz]
  have bound (n) : ∀ᵐ y ∂volume, ‖⟪v n y,mask D x y⟫‖ ≤ ‖f y‖ * C := by
    filter_upwards [hv n,mask_ae D x,hf] with y hy hz he
    rw [Real.inner_apply,norm_mul,mul_comm,hy,hz,mean hD (hpos n) hu.measurable]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
    · by_cases hk : y ∈ spatialDomain D
      · rw [indicator_of_mem hk,he]
      rw [indicator_of_notMem hk,norm_zero]
      exact norm_nonneg _
    have hh := norm_integral_le_of_norm_le_const (μ:=canonicalWiener)
      (f:=observe D f y ((t n:ℝ)-s n)) (ae_of_all _ (observe_bound D hC₀ hC y _))
    simpa only [probReal_univ,mul_one] using hh
  have hlim : ∀ᵐ y ∂volume, Tendsto (fun n => ⟪v n y,mask D x y⟫) atTop
      (𝓝 ⟪mask D x y,mask D x y⟫) := by
    filter_upwards [ae_all_iff.mpr hv,mask_ae D x,hf] with y hy hz he
    have hi : Tendsto (fun n => v n y) atTop (𝓝 (mask D x y)) := by
      have hr : mask D x y = (spatialDomain D).indicator f y := by
        rw [hz]
        by_cases hk : y ∈ spatialDomain D <;> simp [hk,he]
      rw [hr]
      exact (row_zero hD hu hC₀ hC y (lag_zero hs ht) hpos).congr'
        (Eventually.of_forall fun n => (hy n).symm)
    exact hi.inner tendsto_const_nhds
  have hev := tendsto_integral_of_dominated_convergence (fun y => ‖f y‖ * C)
    (fun n => (L2.integrable_inner (𝕜:=ℝ) (v n) (mask D x)).aestronglyMeasurable)
    ((hu.integrable_of_hasCompactSupport hc).norm.mul_const C) bound hlim
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [L2.inner_def]
  exact hev

theorem smooth_zero (hD : ValidDomain D) (h : ∀ n, s n < t n)
    (hs : Tendsto s atTop (𝓝 r)) (ht : Tendsto t atTop (𝓝 r)) {x : H} (hx : x ∈ Smooth.smooth) :
    Tendsto (fun n => op hD (s n) (t n) x) atTop (𝓝 (mask D x)) := by
  let y := mask D x
  let f := fun n => op hD (s n) (t n) x
  have hm : Tendsto (fun n => 2 * (‖y‖ ^ 2 - ⟪f n,y⟫)) atTop (𝓝 0) := by
    have he := ((smooth_inner hD h hs ht hx).const_sub (‖y‖ ^ 2)).const_mul 2
    rw [show ‖y‖ ^ 2 - ‖mask D x‖ ^ 2 = 0 from sub_self _,mul_zero] at he
    exact he
  have hv : Tendsto (fun n => ‖f n - y‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hm
    have hh : ‖f n‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (sharper hD (h n) x) _
    rw [norm_sub_sq_real]
    linarith
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [dist_eq_norm]
  have he := (Real.continuous_sqrt.tendsto 0).comp hv
  simp only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at he
  exact he

theorem diagonal (D : Domain) (hD : ValidDomain D) :
    Innovations.Diagonal (analyticRows_dom D hD) := by
  intro r x
  refine ⟨mask D x,?_⟩
  intro s t h hs ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp (Smooth.smooth_dense x) (ε/3) he
  filter_upwards [Metric.tendsto_nhds.mp (smooth_zero hD h hs ht hz) (ε/3) he] with n hn
  let S := op hD (s n) (t n)
  have ha : dist (S x) (S z) ≤ dist x z := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact Spatial.heat_contract _ _ _ _
  have hb : dist (mask D z) (mask D x) ≤ dist x z := by
    rw [dist_comm,dist_eq_norm,dist_eq_norm,← map_sub]
    exact mask_bound _ _
  have hc : dist (S z) (mask D z) < ε/3 := hn
  exact (dist_triangle (S x) (S z) (mask D x)).trans_lt
    (by linarith [dist_triangle (S z) (mask D z) (mask D x)])

end OrderChain.Analytic
#check OrderChain.Analytic.diagonal
#print axioms OrderChain.Analytic.smooth_inner
#print axioms OrderChain.Analytic.diagonal
