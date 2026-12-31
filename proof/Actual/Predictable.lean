import Actual.Ball
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ q k C t s : ℝ} {J : Test → Ω → ℝ}

theorem heat_norm (path : Paths.WeakData P F a μ X u) (hs : s ∈ Ioc 0 t)
    (op : Operator P X s.toNNReal J) (bound : SmoothedBound P μ J s.toNNReal k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (x : ℝ) :
    eLpNorm (fun ω => HeatStart.evolve (X s.toNNReal ω) (d^2) x) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (momentConstant (t+1) k γ C (prefactor μ) * (1 + s ^ (-(1/2 : ℝ)))) := by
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
  have hμ : 0 ≤ prefactor μ := by unfold prefactor; positivity
  apply ENNReal.ofReal_le_ofReal
  apply (terminal_growth hr0 hr' hk hg hg' hc hμ hm (heat_envelope μ hr0 x)).trans
  have ht := hs.1.trans_le hs.2
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.rpow_le_rpow_of_nonpos hs.1 hsr.le (by norm_num))) (by unfold momentConstant; positivity)

def predictC (μ : FiniteMeasure ℝ) (t k γ C : ℝ) :=
  ballFactor * momentConstant (t+1) k γ C (prefactor μ)

theorem slice_norm (path : Paths.WeakData P F a μ X u) (hs : s ∈ Ioc 0 t)
    (op : Operator P X s.toNNReal J) (bound : SmoothedBound P μ J s.toNNReal k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q)
    (he : ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω)) :
    ∀ᵐ x ∂volume, (∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ^ (1/q : ℝ) ≤
      ENNReal.ofReal (predictC μ t k γ C * (1 + s ^ (-(1/2 : ℝ)))) := by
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
      (predictC μ t k γ C * (1 + s ^ (-(1/2 : ℝ))))) atTop) _ (liminf_const _).le
  refine liminf_le_liminf ?_
  filter_upwards with n
  have hle : ∀ᵐ ω ∂P, ‖ballValue (v ω) (radius n) x‖ ≤ ballFactor *
      ‖HeatStart.evolve (X s.toNNReal ω) ((radius n)^2) x‖ :=
    he.mono fun ω hw => ball_le _ (hvm ω) hw (radius_pos n) _
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hb n) hle _).trans
  rw [predictC,mul_assoc,ENNReal.ofReal_mul ballFactor_pos.le]
  exact mul_le_mul_right (heat_norm path hs op bound hk hg hg' hc hq (radius_pos n) (radius_small n) x) _

theorem predictable_norm (path : Paths.WeakData P F a μ X u)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q) (t : ℝ) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (predictC μ t k γ C * (1 + z.1 ^ (-(1/2 : ℝ)))) := by
  have he := (left_iff_current (fun _ => path.adapted.measurable) path.cadlag).mp path.leftDensity
  have hd := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  have hu := field_measurable F path.predictable
  have hu' : Measurable (fun y : (ℝ × ℝ) × Ω => (u y.1.1.toNNReal y.2 y.1.2 : ℝ≥0∞)^q) :=
    (hu.comp measurable_swap).coe_nnreal_ennreal.pow_const _
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hd] with s hs he'
    obtain ⟨J,op,b⟩ := smoothing s.toNNReal
    exact slice_norm path hs op b hk hg hg' hc hq he'
  · exact measurableSet_le ((hu'.lintegral_prod_right' (ν:=P)).pow_const _) (by fun_prop)

theorem predictC_nonneg (μ : FiniteMeasure ℝ) {C : ℝ} (ht : 0 < t) (k γ : ℝ) (hc : 0 ≤ C) :
    0 ≤ predictC μ t k γ C := by
  exact mul_nonneg ballFactor_pos.le (by unfold momentConstant prefactor; positivity)

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- No fixed-time density hypothesis. -/
theorem gaussian_predictable (h : Gaussian.WeakSolution W γ μ X u) (ht : 0 < t) (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ^ (1/q : ℝ) ≤
        ENNReal.ofReal (K * (1 + z.1 ^ (-(1/2 : ℝ)))) := by
  have hq1 : 1 ≤ q := by linarith
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  have hc : 0 ≤ whiteBound γ q := ENNReal.toReal_nonneg
  exact ⟨_,predictC_nonneg μ ht _ _ hc,predictable_norm h.paths (gaussian_smoothed h hq1) hk
    (le_trans (by norm_num) h.admissible.1) h.admissible.2.le hc hq1 t⟩

theorem stable_predictable (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^(α.val*γ) ∂P) ≤
        ENNReal.ofReal (K * (1 + z.1 ^ (-(α.val*γ) / 2))) := by
  have ha0 := zero_lt_one.trans α.property.1
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  have hj := (div_le_iff₀' ha0).mp h.admissible.1
  have hj' : α.val*γ < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hk : 0 < scaling α.val γ := div_pos (by linarith [α.property.2]) (by linarith)
  have hc : 0 ≤ jumpBound α γ (α.val*γ) := ENNReal.toReal_nonneg
  let K := predictC μ t (scaling α.val γ) γ (jumpBound α γ (α.val*γ))
  have hK : 0 ≤ K := predictC_nonneg μ ht _ _ hc
  refine ⟨(2 * K)^(α.val*γ),by positivity,?_⟩
  have hs : ∀ᵐ z ∂(volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ), 0 < z.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono fun _ hz => hz.1
  filter_upwards [hs,predictable_norm h.paths (stable_smoothed h hj hj') hk hg0
    h.admissible.2.le hc hj t] with z hz h'
  exact stable_power hz (zero_lt_one.trans_le hj) hK h'
end SHEClosed.Actual
