import Actual.SpatialMoment

/- Pointwise Gaussian envelope controlled only by the 128-mass.
   The density argument below follows Actual.Predictable with the
   spatially varying envelope kept inside the moment bound. -/
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxClock
open Real

def wide (L x : ℝ) := √128 * |L| * exp (x^2/128)

theorem wide_nonneg (L x : ℝ) : 0 ≤ wide L x := by unfold wide; positivity

theorem kernel_wide {s : ℝ} (hs : 0 < s) (hs' : s ≤ 2) (x y : ℝ) :
    heatKernel s (x-y) ≤ (√128 * exp (x^2/128) * s^(-(1/2:ℝ))) * heatKernel 128 y := by
  have he : -(x-y)^2/(2*s) ≤ x^2/128 + (-(y^2)/(2*128)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 64-s by linarith),
      mul_nonneg (sq_nonneg (2*x-y)) hs.le, sq_nonneg (x-y)]
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at h
  rw [heatKernel,ite_eq_left hs,heatKernel,ite_eq_left (by norm_num : (0:ℝ)<128)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (√(2*π*s))⁻¹)).trans_eq ?_
  rw [Real.rpow_neg hs.le,← Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity : 0 ≤ 2*π),
    Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
  field_simp

def mass (μ : FiniteMeasure ℝ) := ∫ y, heatKernel 128 y ∂μ.toMeasure

theorem wide_envelope {s L : ℝ} {μ : FiniteMeasure ℝ}
    (hL : mass μ ≤ L) (hs : 0 < s) (hs' : s ≤ 2) (x : ℝ) :
    HeatStart.evolve μ s x ≤ wide L x * s^(-(1/2:ℝ)) := by
  have hi : Integrable (fun y => heatKernel 128 y) μ.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using
      HeatStart.slice_integrable μ (by norm_num : (0:ℝ) < 128) 0
  let B := √128 * exp (x^2/128) * s^(-(1/2:ℝ))
  have hm := integral_mono (HeatStart.slice_integrable μ hs x) (hi.const_mul B)
    (kernel_wide hs hs' x)
  rw [integral_const_mul] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left (hL.trans (le_abs_self L))
    (show 0 ≤ B by unfold B; positivity)).trans_eq (by unfold B wide; ring))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ q k C t s L : ℝ} {J : Test → Ω → ℝ}

theorem heat_norm (path : Paths.WeakData P F a μ X u) (hL : mass μ ≤ L) (ht₁ : t ≤ 1) (hs : s ∈ Ioc 0 t)
    (op : Operator P X s.toNNReal J) (bound : SmoothedBound P μ J s.toNNReal k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (x : ℝ) :
    eLpNorm (fun ω => HeatStart.evolve (X s.toNNReal ω) (d^2) x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (momentConstant (t+1) k γ C (wide L x) * (1 + s ^ (-(1/2 : ℝ)))) := by
  let r := s + d^2
  have hsr : s < r := lt_add_of_pos_right _ (by positivity)
  have hr : (s.toNNReal:ℝ) < r := by rwa [Real.coe_toNNReal _ hs.1.le]
  have hr' : r ≤ t+1 := add_le_add hs.2 (by nlinarith)
  have hr0 := hs.1.trans hsr
  let Z := J (onTime s.toNNReal (MildKernel.φ r x))
  have he : (fun ω => HeatStart.evolve (X s.toNNReal ω) (d^2) x) =ᵐ[P]
      (fun _ => HeatStart.evolve μ r x) + Z := by
    filter_upwards [op.smoothed path.cadlag path.initial hr x] with ω hw
    rw [Real.coe_toNNReal _ hs.1.le,show r - s = d^2 by unfold r; ring] at hw
    exact hw
  have hp := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
  have hm := HeatStart.nonneg μ r x
  rw [eLpNorm_congr_ae he]
  apply (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)).trans
  rw [eLpNorm_const' _ hp ENNReal.ofReal_ne_top,measure_univ,ENNReal.one_rpow,mul_one,
    Real.eNorm_of_nonneg hm]
  apply (add_le_add le_rfl (unscale hr0 hm _ Z (bound r hr x))).trans
  rw [← ENNReal.ofReal_add hm (by positivity)]
  have hμ : 0 ≤ wide L x := wide_nonneg _ _
  apply ENNReal.ofReal_le_ofReal
  apply (terminal_growth hr0 hr' hk hg hg' hc hμ hm (wide_envelope hL hr0 (by linarith) x)).trans
  have ht := hs.1.trans_le hs.2
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.rpow_le_rpow_of_nonpos hs.1 hsr.le (by norm_num))) (by unfold momentConstant; positivity)

def predictC (L t k γ C x : ℝ) :=
  ballFactor * momentConstant (t+1) k γ C (wide L x)

theorem slice_norm (path : Paths.WeakData P F a μ X u) (hL : mass μ ≤ L) (ht₁ : t ≤ 1) (hs : s ∈ Ioc 0 t)
    (op : Operator P X s.toNNReal J) (bound : SmoothedBound P μ J s.toNNReal k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q)
    (he : ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω)) :
    ∀ᵐ x ∂volume, (∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ^ (1/q : ℝ) ≤
      ENNReal.ofReal (predictC L t k γ C x * (1 + s ^ (-(1/2 : ℝ)))) := by
  let v := u s.toNNReal
  have hv : Measurable (Function.uncurry v) :=
    (field_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ => (p.1,s,p.2)) by fun_prop)
  have hvm (ω : Ω) : Measurable (v ω) := hv.comp measurable_prodMk_left
  have hi : ∀ᵐ ω ∂P, Integrable fun x => (v ω x : ℝ) :=
    he.mono fun ω hw => density_integrable _ (hvm ω) hw
  filter_upwards [ball_limit hv hi] with x hx
  have hf : AEStronglyMeasurable (fun ω => (v ω x : ℝ)) P :=
    (NNReal.continuous_coe.measurable.comp (hv.comp measurable_prodMk_right)).aestronglyMeasurable
  have hb (n) : AEStronglyMeasurable (fun ω => ballValue (v ω) (radius n) x) P :=
    ((ball_measurable hv (radius_pos n)).comp measurable_prodMk_right).aestronglyMeasurable
  have hnorm := Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal q) hb _ hf hx
  have hq0 := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal hq0.le] at hnorm
  simp only [Real.eNorm_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] at hnorm
  apply hnorm.trans
  apply le_trans (b:=liminf (fun _ : ℕ => ENNReal.ofReal
      (predictC L t k γ C x * (1 + s ^ (-(1/2 : ℝ))))) atTop) _ (liminf_const _).le
  refine liminf_le_liminf ?_
  filter_upwards with n
  have hle : ∀ᵐ ω ∂P, ‖ballValue (v ω) (radius n) x‖ ≤ ballFactor *
      ‖HeatStart.evolve (X s.toNNReal ω) ((radius n)^2) x‖ :=
    he.mono fun ω hw => ball_le _ (hvm ω) hw (radius_pos n) _
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hb n) hle _).trans
  rw [predictC,mul_assoc,ENNReal.ofReal_mul ballFactor_pos.le]
  exact mul_le_mul_right (heat_norm path hL ht₁ hs op bound hk hg hg' hc hq (radius_pos n) (radius_small n) x) _

theorem predictable_norm (path : Paths.WeakData P F a μ X u) (hL : mass μ ≤ L) (ht₁ : t ≤ 1)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (predictC L t k γ C z.2 * (1 + z.1 ^ (-(1/2 : ℝ)))) := by
  have he := (left_iff_current (fun _ => path.adapted.measurable) path.cadlag).mp path.leftDensity
  have hd := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  have hu := field_measurable F path.predictable
  have hu' : Measurable (fun y : (ℝ × ℝ) × Ω => (u y.1.1.toNNReal y.2 y.1.2 : ℝ≥0∞)^q) :=
    (hu.comp measurable_swap).coe_nnreal_ennreal.pow_const _
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hd] with s hs he'
    obtain ⟨J,op,b⟩ := smoothing s.toNNReal
    exact slice_norm path hL ht₁ hs op b hk hg hg' hc hq he'
  · exact measurableSet_le ((hu'.lintegral_prod_right' (ν:=P)).pow_const _) (by unfold predictC momentConstant wide; fun_prop)

end SHEClosed.Actual.BoxClock
#print axioms SHEClosed.Actual.BoxClock.wide_envelope
#print axioms SHEClosed.Actual.BoxClock.predictable_norm
