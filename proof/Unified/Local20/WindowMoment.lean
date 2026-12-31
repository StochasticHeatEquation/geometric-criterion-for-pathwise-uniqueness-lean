import Unified.Local20.WindowPaste

/-! A first moment of the original space-time L² norm suffices, uniformly
over bounded stopping windows. No second moment in probability is used. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

def factor (h k : ℝ) : ℝ≥0∞ :=
  ‖h ^ (-k)‖ₑ * ENNReal.ofReal (h⁻¹ * (Real.sqrt h)⁻¹) ^ (1/2:ℝ)

theorem factor_fin (h k : ℝ) : factor h k ≠ ∞ := by
  unfold factor
  finiteness

theorem pull_norm {d : ℝ} (hd : 0 < d) (s k x : ℝ) (f : Field) :
    eLpNorm' (weight • (d ^ (-k) • (f ∘ coord d s x))) 2 slab ≤
      factor d k * eLpNorm' f 2 (physical d s) := by
  refine le_trans (eLpNorm'_mono_ae (g := d ^ (-k) • (f ∘ coord d s x))
    (by norm_num : (0:ℝ) ≤ 2) ?_) ?_
  · filter_upwards [slab_time_ae] with p hp
    change ‖weight p * ((d ^ (-k) • (f ∘ coord d s x)) p)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg ((d ^ (-k) • (f ∘ coord d s x)) p)) (weight_unit hp.2)
  · rw [eLpNorm'_const_smul _ (by norm_num : (0:ℝ) < 2),eLpNorm',eLpNorm']
    simp only [Function.comp_apply]
    rw [← (coord_embedding hd s x).lintegral_map (fun y => ‖f y‖ₑ ^ (2:ℝ)),coord_map hd,
      lintegral_smul_measure,smul_eq_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      factor,mul_assoc]

def SpaceMean (P : Measure Ω) (u : Paths.Field Ω) (T : ℝ≥0) :=
  (∫⁻ ω, eLpNorm' (val u ω) 2 (Clock.spaceTime T) ∂P) < ∞

theorem zoom_finite (hτ : Stopped F τ) (hh : 0 < h) (k x : ℝ)
    (p : Paths.PredictableField F.predictable u) {T : ℝ≥0}
    (ht : ∀ᵐ ω ∂P, τ ω + h ≤ T) (hi : SpaceMean P u T) :
    FiniteWeighted P 2 (zoom u h k τ x) := by
  have hp := zoom_pred hτ hh p k x
  let Z := zoom u h k τ x
  let N := fun ω => eLpNorm' (weight • Z ω) 2 slab
  have hm : Measurable N := by
    let g := fun q : Ω × ℝ × ℝ => weight q.2 * readField Z q.2.1.toNNReal q.1 q.2.2
    have hg : Measurable g := (measurable_weight.comp measurable_snd).mul hp.meas
    convert ((hg.eNorm.pow_const (2:ℝ)).lintegral_prod_right' (ν := slab)).pow_const
      ((1:ℝ)/2) using 1
    funext ω
    unfold N eLpNorm'
    apply congrArg (fun r : ℝ≥0∞ => r ^ ((1:ℝ)/2))
    apply lintegral_congr_ae
    filter_upwards [slab_time_ae] with q hq
    simp only [g,readField,Real.coe_toNNReal _ hq.1,Prod.mk.eta]
    rfl
  have he : (∫⁻ ω, N ω ∂P) < ∞ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (factor_fin h k)) hi)
    rw [← lintegral_const_mul' _ _ (factor_fin h k)]
    apply lintegral_mono_ae
    filter_upwards [ht] with ω hw
    have hs : physical h (τ ω) ≤ Clock.spaceTime T := Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc (τ ω).coe_nonneg (NNReal.coe_le_coe.mpr hw))
        le_rfl) le_rfl
    exact (pull_norm (d := h) hh (τ ω) k x (val u ω)).trans
      (mul_le_mul_right (eLpNorm'_mono_measure _ hs (by norm_num)) _)
  exact ⟨ae_of_all _ (zoom_meas p h k τ x),(ae_lt_top hm he.ne).mono fun _ hw => hw.ne,
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable he.ne⟩

end Unified.Local20.Window

#check Unified.Local20.Window.zoom_finite
#print axioms Unified.Local20.Window.pull_norm
#print axioms Unified.Local20.Window.zoom_finite
