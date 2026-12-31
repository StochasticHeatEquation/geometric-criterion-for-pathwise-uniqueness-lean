import Group15V2.Semigroup
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

variable {H : Set ℝ} {d t s : ℝ}

theorem km (mh : MeasurableSet H) (d : ℝ)
    {E : Type*} [MeasurableSpace E] {u x y : E → ℝ} (hu : Measurable u)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => killed H d (u z) (x z) (y z)) := by
  have mk : Measurable (fun z : ℝ × ℝ => heatKernel z.1 z.2) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
    fun_prop
  unfold killed
  exact Measurable.ite ((hx mh).inter (hy mh))
    ((mk.comp (hu.prodMk (hx.sub hy))).sub
      (mk.comp (hu.prodMk (((measurable_const (a:=2*d)).sub hx).sub hy)))) measurable_const

theorem transport {E : Type*} [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    (side : H = Ioi d ∨ H = Iio d) (hs : 0 < s)
    {u z f : E → ℝ} (hu : Measurable u) (hz : Measurable z) (hf : Measurable f)
    (hpos : ∀ᵐ i ∂ν, 0 < u i ∧ 0 ≤ f i) (x : ℝ)
    (hi : Integrable (fun i => killed H d (s+u i) x (z i) * f i) ν) :
    (∫ y, killed H d s x y * (∫ i, killed H d (u i) y (z i) * f i ∂ν)) =
      ∫ i, killed H d (s+u i) x (z i) * f i ∂ν := by
  have mh : MeasurableSet H := by
    rcases side with rfl|rfl
    · exact measurableSet_Ioi
    · exact measurableSet_Iio
  let G := fun p : E × ℝ => killed H d s x p.2 * (killed H d (u p.1) p.2 (z p.1) * f p.1)
  have mg : Measurable G := (km mh d measurable_const measurable_const measurable_snd).mul
    ((km mh d (hu.comp measurable_fst) measurable_snd (hz.comp measurable_fst)).mul
      (hf.comp measurable_fst))
  have he (i) (h : 0 < u i) :
      (∫ y, G (i,y)) = killed H d (s+u i) x (z i) * f i := by
    simp only [G,← mul_assoc,integral_mul_const,semigroup side hs h]
  have hg : Integrable G (ν.prod volume) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hpos] with i h
      refine ((integrable_heatKernel_mul_heatKernel hs h.1 x (z i)).mul_const (f i)).mono'
        (mg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards with y
      have a := killed_bounds side hs x y
      have b := killed_bounds side h.1 y (z i)
      dsimp only [G]
      rw [← mul_assoc,Real.norm_of_nonneg (mul_nonneg (mul_nonneg a.1 b.1) h.2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul a.2 b.2 b.1 (heatKernel_nonneg _ _)) h.2
    · refine hi.congr ?_
      filter_upwards [hpos] with i h
      rw [← he i h.1]
      apply integral_congr_ae
      filter_upwards with y
      exact (Real.norm_of_nonneg (mul_nonneg (killed_bounds side hs x y).1
        (mul_nonneg (killed_bounds side h.1 y (z i)).1 h.2))).symm
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (f:=fun i y => G (i,y)) hg]
  exact integral_congr_ae (hpos.mono fun i h => he i h.1)

end Group15V2.Halfline

end
open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

variable {C c t : ℝ} {H : Set ℝ} {d : ℝ}

/-- Time cancellation after spatial composition. A and w are the killed
initial and two-time reads. The proof never takes a pointwise-in-time
derivative of the density. -/
theorem remove_rate (hC : 0 < C) (ht : 0 < t)
    (A v : ℝ) (w g : ℝ → ℝ)
    (hw : IntegrableOn w (Ioo 0 t)) (hg : IntegrableOn g (Ioo 0 t))
    (hm : Measurable (fun r => C*w r - c*g r))
    (hv : v = Real.exp (-C*t) * A +
      ∫ r in Ioo 0 t, Real.exp (-C*(t-r)) * (C*w r - c*g r))
    (hcomp : ∀ s ∈ Ioo 0 t, w s = Real.exp (-C*s)*A +
      ∫ r in Ioo 0 s, Real.exp (-C*(s-r)) * (C*w r - c*g r)) :
    v = A - c * ∫ r in Ioo 0 t, g r := by
  have hi : IntegrableOn (fun r => C*w r - c*g r) (Ioo 0 t) :=
    (hw.const_mul C).sub (hg.const_mul c)
  have he := time_cancellation hC hm hi
  have heq : (∫ s in Ioo 0 t, ∫ r in Ioo 0 s, Real.exp (-C*(s-r)) * (C*w r - c*g r)) =
      ∫ s in Ioo 0 t, w s - Real.exp (-C*s)*A := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    linarith [hcomp s hs]
  have hI : IntegrableOn (fun s => Real.exp (-C*s)*A) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [heq,integral_sub hw hI, integral_sub (hw.const_mul C) (hg.const_mul c),
    integral_const_mul,integral_const_mul,integral_mul_const] at he
  have he' := exp_weight_integral C ht.le
  simp only [sub_zero] at he'
  have H₁ := congrArg (fun y : ℝ => y*A) he'
  linarith only [he,hv,H₁]

def readK (H : Set ℝ) (d t x : ℝ) (b : Profile) (r : ℝ) :=
  ∫ y, killed H d (t-r) x y * b (r,y)

end Group15V2.Halfline

#print axioms Group15V2.Halfline.transport
#print axioms Group15V2.Halfline.remove_rate
