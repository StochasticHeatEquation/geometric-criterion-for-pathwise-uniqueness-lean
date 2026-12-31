import Unified.Theory10.PathHeat

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10


namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

include bm in
theorem free_law (q : Lag) (hq : 0 < q.1) :
    whole.trans W q = volume.withDensity
      (fun x => ENNReal.ofReal (heatKernel q.1 (q.2-x))) := by
  let t : ℝ≥0 := ⟨q.1,hq.le⟩
  have ht : t ≠ 0 := (show 0 < t from hq).ne'
  have hl : HasLaw (endpoint q) (gaussianReal q.2 t) W := by
    have e : q.1.toNNReal = t := NNReal.eq (Real.coe_toNNReal _ hq.le)
    change HasLaw (fun w : Traj => q.2 + w q.1.toNNReal) _ _
    simpa only [e,zero_add] using gaussianReal_const_add (bm.hasLaw_eval t) q.2
  have he : whole.trans W q = W.map (endpoint q) := by
    ext s hs
    rw [whole_eval W q hs,Measure.map_apply (eval_meas q) hs]
  rw [he,hl.map_eq,gaussianReal_of_var_ne_zero _ ht]
  congr 1
  funext x
  rw [heatKernel_sub_eq_gaussianPDFReal hq]
  rfl

/-- Survival weight relative to the free endpoint law. Clipping changes
no transition measure and gives a pointwise estimate, even on null rows. -/
def weight (q : Lag) (x : ℝ) :=
  min (((V.trans W).rnDeriv (whole.trans W)) q x) 1

def density (q : Lag) (x : ℝ) :=
  heatKernel q.1 (q.2-x) * (V.weight W q x).toReal

theorem weight_meas : Measurable (Function.uncurry (V.weight W)) :=
  (Kernel.measurable_rnDeriv (V.trans W) (whole.trans W)).min measurable_const

theorem density_meas : Measurable (Function.uncurry (V.density W)) := by
  have hh : Measurable (fun z : Lag × ℝ => heatKernel z.1.1 (z.1.2-z.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) _ measurable_const
    fun_prop
  exact hh.mul (V.weight_meas W).ennreal_toReal

theorem density_nonneg (q : Lag) (x : ℝ) : 0 ≤ V.density W q x :=
  mul_nonneg (heatKernel_nonneg _ _) ENNReal.toReal_nonneg

theorem density_le (q : Lag) (x : ℝ) : V.density W q x ≤ heatKernel q.1 (q.2-x) := by
  have h : V.weight W q x ≤ 1 := min_le_right ..
  exact mul_le_of_le_one_right (heatKernel_nonneg _ _)
    ((ENNReal.toReal_mono (by simp) h).trans_eq ENNReal.toReal_one)

theorem weighted (q : Lag) :
    (whole.trans W q).withDensity (V.weight W q) = V.trans W q := by
  have h := V.dominated W q
  have he : V.weight W q =ᵐ[whole.trans W q] (V.trans W q).rnDeriv (whole.trans W q) := by
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure
      (κ := V.trans W) (η := whole.trans W) (a := q),Measure.rnDeriv_le_one_of_le h]
      with x hx hl
    rw [weight,hx]
    exact min_eq_left hl
  rw [withDensity_congr_ae he,Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)]

theorem weight_density {r : ℝ → ℝ≥0∞} {d : ℝ → ℝ}
    (hr : Measurable r) (ht : ∀ x, r x ≠ ∞) (hd : Measurable d) (hn : ∀ x, 0 ≤ d x) :
    (volume : Measure ℝ).withDensity (fun x => ‖d x * (r x).toReal‖ₑ) =
      (volume.withDensity (fun x => ENNReal.ofReal (d x))).withDensity r := by
  rw [← withDensity_mul volume hd.ennreal_ofReal hr]
  congr 1
  funext x
  rw [← ofReal_norm,Real.norm_of_nonneg (mul_nonneg (hn x) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (hn x),ENNReal.ofReal_toReal (ht x)]
  rfl

theorem row_transfer {r : ℝ → ℝ≥0∞} {d k : ℝ → ℝ} {μ ν : Measure ℝ}
    (hr : Measurable r) (ht : ∀ x, r x ≠ ∞) (hd : Measurable d) (hn : ∀ x, 0 ≤ d x)
    (hk : ∀ x, k x = d x * (r x).toReal)
    (hh : μ = volume.withDensity (fun x => ENNReal.ofReal (d x)))
    (he : μ.withDensity r = ν) :
    volume.withDensity (fun x => ‖k x‖ₑ) = ν := by
  simp only [hk]
  rw [weight_density hr ht hd hn,← hh,he]

theorem weight_row (q : Lag) : Measurable (V.weight W q) :=
  (Kernel.measurable_rnDeriv_right (V.trans W) (whole.trans W) q).min measurable_const

theorem weight_fin (q : Lag) (x : ℝ) : V.weight W q x ≠ ∞ := by
  have h : V.weight W q x ≤ 1 := min_le_right ..
  exact ne_top_of_le_ne_top (by simp) h

theorem heat_row (q : Lag) (hq : 0 < q.1) : Measurable (fun x => heatKernel q.1 (q.2-x)) :=
  ((continuous_heatKernel hq).comp (continuous_const.sub continuous_id)).measurable

include bm in
theorem density_law (q : Lag) (hq : 0 < q.1) :
    volume.withDensity (fun x => ‖V.density W q x‖ₑ) = V.trans W q :=
  row_transfer (k := V.density W q) (V.weight_row W q) (V.weight_fin W q)
    (heat_row q hq) (fun _ => heatKernel_nonneg _ _) (fun _ => rfl)
    (free_law W bm q hq) (V.weighted W q)

end Window
end Unified.Theory10
