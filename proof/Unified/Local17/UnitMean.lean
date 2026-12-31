import Unified.Local17.FixedTailWindow

/-! The centered mean at physical time one suffices. Scale both the
state law and the test, then cancel the strictly positive scale factor.
No conditional expectation at a shifted deterministic time is required. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b s d : ℝ} {μ : FM}

def meanAt (K : Law) (μ : FM) (t : ℝ≥0) (d : ℝ) : Prop :=
  Integrable (fun ν => moment ν d) (K t μ) ∧
    (∫ ν, moment ν d ∂K t μ) = moment μ ((t:ℝ)+d)

def unitMean (K : Law) := ∀ μ : FM, ∀ d : ℝ, 0 < d → meanAt K μ 1 d

theorem focus_probe (hs : 0 < s) (hd : 0 < d) (ν : FM) (k : ℝ) :
    moment (focus s k 0 ν) d = s ^ (-k) * moment ν (s*d) := by
  have ht := mul_pos hs hd
  have scale (x : ℝ) : heatKernel d ((x-0)/Real.sqrt s) =
      Real.sqrt s * heatKernel (s*d) x := by
    rw [sub_zero, heatKernel, ite_eq_left hd, heatKernel, ite_eq_left ht, div_pow,
      Real.sq_sqrt hs.le, show 2*Real.pi*(s*d) = s*(2*Real.pi*d) by ring,
      Real.sqrt_mul hs.le, mul_inv_rev,
      show -(x^2/s)/(2*d) = -x^2/(2*(s*d)) by ring]
    have hp := (Real.sqrt_pos.mpr hs).ne'
    field_simp
  change (∫ z, heatKernel d z ∂(ENNReal.ofReal (s ^ (-k-1/2)) •
    (ν : Measure ℝ).map (fun z => (z-0)/Real.sqrt s))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (continuous_heatKernel hd).aestronglyMeasurable]
  simp_rw [scale, integral_const_mul]
  rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hs, sub_add_cancel]
  rfl

theorem mean_of_unit (z : scaling K k) (one : unitMean K)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ) (t : ℝ≥0) (hd : 0 < d) (μ : FM) :
    meanAt K μ t d := by
  by_cases ht : t = 0
  · unfold meanAt
    rw [ht,ini,NNReal.coe_zero,zero_add]
    have m := (moment_meas hd).stronglyMeasurable
    exact ⟨integrable_dirac' m (by finiteness),integral_dirac' _ _ m⟩
  have hp := NNReal.coe_pos.mpr (pos_of_ne_zero ht)
  have q := div_pos hd hp
  have e := z t t 0 hp hp.le le_rfl μ
  rw [Real.toNNReal_coe, div_self hp.ne', Real.toNNReal_one] at e
  have h := one (focus t k 0 μ) _ q
  unfold meanAt at h
  rw [← e,integrable_map_measure (moment_meas q).aestronglyMeasurable
    (focus_meas _ _ _).aemeasurable,integral_map (focus_meas _ _ _).aemeasurable
    (moment_meas q).aestronglyMeasurable,NNReal.coe_one,focus_probe hp (by positivity)] at h
  simp only [Function.comp_def,focus_probe hp q,mul_div_cancel₀ _ hp.ne',
    integral_const_mul,mul_add,mul_one] at h
  have p := (Real.rpow_pos_of_pos hp (-k)).ne'
  refine ⟨?_,mul_left_cancel₀ p h.2⟩
  have i := h.1.const_mul ((t:ℝ)^(-k))⁻¹
  simpa only [inv_mul_cancel_left₀ p] using i

theorem heat_of_unit [∀ t, IsMarkovKernel (K t)] (z : scaling K k) (one : unitMean K)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
    heatRead K s μ := by
  have m := mean_of_unit z one ini (1-s).toNNReal (mul_pos hs.1 (by norm_num : (0:ℝ)<128)) μ
  unfold meanAt at m
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),show 1-s+s*128=1+127*s by ring] at m
  exact ⟨measure_univ,m⟩

theorem narrow_of_unit (z : scaling K k) (one : unitMean K)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ) : narrowLaw K k := by
  intro s hs μ
  have m := mean_of_unit z one ini (1-s).toNNReal hs.1 μ
  unfold meanAt at m
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),sub_add_cancel] at m
  have mg := moment_meas zero_lt_one
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),
    integrable_map_measure mg.aestronglyMeasurable (focus_meas _ _ _).aemeasurable,
    integral_map (focus_meas _ _ _).aemeasurable mg.aestronglyMeasurable]
  simp only [Function.comp_def, focus_narrow hs.1, integral_const_mul,m.2]
  exact ⟨m.1.const_mul _,trivial⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.meanAt
#print axioms Unified.Local17.Physical.meanAt
#check Unified.Local17.Physical.unitMean
#print axioms Unified.Local17.Physical.unitMean
#check Unified.Local17.Physical.focus_probe
#print axioms Unified.Local17.Physical.focus_probe
#check Unified.Local17.Physical.mean_of_unit
#print axioms Unified.Local17.Physical.mean_of_unit
#check Unified.Local17.Physical.heat_of_unit
#print axioms Unified.Local17.Physical.heat_of_unit
#check Unified.Local17.Physical.narrow_of_unit
#print axioms Unified.Local17.Physical.narrow_of_unit
