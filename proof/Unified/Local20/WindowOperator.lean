import Unified.Local20.WindowIntegral

/-! The bounded dilation from the original convolution space to the
weighted unit slab. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
variable {h : ℝ≥0} (hh : 0 < h) (k x : ℝ)

theorem physical_le (d s : ℝ) : physical d s ≤ volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

theorem coord_ac {d : ℝ} (hd : 0 < d) (s x : ℝ) :
    QuasiMeasurePreserving (coord d s x) slab (physical d s) :=
  ⟨(coord_embedding hd s x).measurable.aemeasurable,by rw [coord_map hd]; exact Measure.smul_absolutelyContinuous⟩

include hh in
theorem coord_ae {Q : Plane → Prop} (hq : ∀ᵐ p ∂volume, Q p) :
    ∀ᵐ p ∂slab, Q (coord h 0 x p) :=
  (coord_ac (d := h) hh 0 x).ae (ae_mono (physical_le _ _) hq)

def transform (h : ℝ≥0) (k x : ℝ) (f : Conv.Space) : Field :=
  weight • ((h:ℝ)^(-k) • ((f : Field) ∘ coord h 0 x))

include hh in
theorem transform_bound (f : Conv.Space) :
    eLpNorm' (transform h k x f) 2 slab ≤ factor h k * ‖f‖ₑ := by
  refine (pull_norm (d := h) hh 0 k x f).trans ?_
  refine mul_le_mul_right ?_ _
  rw [Lp.eNorm_def,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable _),ENNReal.toReal_ofNat]
  exact eLpNorm'_mono_measure _ (physical_le _ _) (by norm_num)

include hh in
theorem transform_mem (f : Conv.Space) : MemLp (transform h k x f) 2 slab := by
  have hm : Measurable (transform h k x f) :=
    measurable_weight.smul (measurable_const.smul
      ((Lp.stronglyMeasurable f).measurable.comp (coord_embedding (h := h) hh 0 x).measurable))
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
    hm.aestronglyMeasurable,ENNReal.toReal_ofNat]
  exact lt_of_le_of_lt (transform_bound hh k x f)
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (factor_fin _ _)) (by finiteness))

def imageLp (f : Conv.Space) : Hilbert := (transform_mem hh k x f).toLp _

theorem image_ae (f : Conv.Space) :
    imageLp hh k x f =ᵐ[slab] transform h k x f := (transform_mem hh k x f).coeFn_toLp

def dilationLinear : Conv.Space →ₗ[ℝ] Hilbert where
  toFun := imageLp hh k x
  map_add' f g := by
    apply Lp.ext
    filter_upwards [image_ae hh k x (f+g),Lp.coeFn_add (imageLp hh k x f) (imageLp hh k x g),
      image_ae hh k x f,image_ae hh k x g,coord_ae hh x (Lp.coeFn_add f g)] with p ha hb hc hd he
    rw [ha,hb,Pi.add_apply,hc,hd]
    change weight p * ((h:ℝ)^(-k) * (f+g : Conv.Space) (coord h 0 x p)) =
      weight p * ((h:ℝ)^(-k) * f (coord h 0 x p)) + weight p * ((h:ℝ)^(-k) * g (coord h 0 x p))
    rw [he,Pi.add_apply,mul_add,mul_add]
  map_smul' c f := by
    change imageLp hh k x (c • f) = c • imageLp hh k x f
    apply Lp.ext
    filter_upwards [image_ae hh k x (c • f),Lp.coeFn_smul c (imageLp hh k x f),
      image_ae hh k x f,coord_ae hh x (Lp.coeFn_smul c f)] with p ha hb hc hd
    rw [ha,hb,Pi.smul_apply,hc]
    change weight p * ((h:ℝ)^(-k) * (c • f : Conv.Space) (coord h 0 x p)) =
      c * (weight p * ((h:ℝ)^(-k) * f (coord h 0 x p)))
    rw [hd,Pi.smul_apply,smul_eq_mul]
    ring

def dilation : Conv.Space →L[ℝ] Hilbert :=
  (dilationLinear hh k x).mkContinuous (factor h k).toReal (by
    intro f
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (factor_fin h k) (eNorm_ne_top))
      (transform_bound hh k x f)
    rw [ENNReal.toReal_mul,toReal_eNorm] at hb
    change ‖imageLp hh k x f‖ ≤ _
    rw [← toReal_eNorm,weighted_two_norm (image_ae hh k x f)]
    exact hb)

theorem dilation_ae (f : Conv.Space) :
    dilation hh k x f =ᵐ[slab] transform h k x f := image_ae hh k x f

end Unified.Local20.Window

#check Unified.Local20.Window.dilation
#print axioms Unified.Local20.Window.dilation_ae
