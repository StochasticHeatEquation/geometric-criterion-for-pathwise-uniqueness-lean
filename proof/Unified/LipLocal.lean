import Unified.LipDriver

/-! Heat decay on a short window. The earlier part vanishes once its
stopped norm is zero. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Couple.Lip
open Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T r t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {M N L : ℝ≥0 → Ω → Space}
variable {b : ℝ → ℝ → ℝ} {A : Set ℝ} {K α : ℝ} {d : ℝ≥0}

omit m in
theorem kernel_sub (hb : Coefficient b A K) (T s : ℝ≥0) (u v : Paths.Field Ω)
    (ω : Ω) (y : ℝ) :
    kernel b T u s ω y - kernel b T v s ω y =
      (b y (u s ω y) - b y (v s ω y)) • atom T s y := by
  simp only [kernel,Conv.integrand,amp,Real.coe_toNNReal _ (hb.nonneg _ _),
    Real.rpow_one,sub_smul]

omit m in
theorem slice_supported (hb : Coefficient b A K) (T : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (u v : Paths.Field Ω) (ω : Ω) :
    (Prod.snd ⁻¹' A).indicator (slice (driver b T τ u v) ω) =
       slice (driver b T τ u v) ω := by
  funext p
  by_cases hp : p ∈ Prod.snd ⁻¹' A
  · exact indicator_of_mem hp _
  rw [indicator_of_notMem hp]
  have h : p.2 ∉ A := hp
  unfold slice driver
  split
  · rw [kernel_sub hb,hb.supp p.2 h,hb.supp p.2 h,sub_self,zero_smul]
  · rfl

omit m in
theorem short_point (hb : Coefficient b A K) {s : ℝ≥0} (hs : 0 < s)
    (ht : T ≤ r + d) {ω : Ω} {y : ℝ}
    (hz : s ≤ r → stopField τ (diff u v) s ω y = 0) :
    ‖driver b T τ u v s ω y‖ ≤ (K * heatNorm d) * ‖stopField τ (diff u v) s ω y‖ := by
  by_cases h : (s : WithTop ℝ≥0) ≤ τ ω
  · simp only [driver,ite_eq_left h,kernel_sub hb,stopField,ite_eq_left (And.intro hs h),
      diff,Real.norm_eq_abs,norm_smul] at hz ⊢
    rcases le_total s r with hl|hl
    · have he : u s ω y = v s ω y := NNReal.eq (sub_eq_zero.mp (hz hl))
      simp [he]
    rw [mul_right_comm K]
    exact mul_le_mul (hb.lip _ _ _) (atom_le y hl ht) (norm_nonneg _)
      (le_trans (abs_nonneg _) (hb.lip y _ _))
  · simp only [driver,stopField,ite_eq_right h,ite_eq_right (mt And.right h),norm_zero,mul_zero, le_refl]

omit m in
theorem short_norm (hb : Coefficient b A K) (ht : T ≤ r + d) {ω : Ω}
    (hz : error τ u v r ω = 0) :
    ∀ᵐ p ∂Clock.spaceTime T, ‖slice (driver b T τ u v) ω p‖ ≤
      (K * heatNorm d) * ‖slice (stopField τ (diff u v)) ω p‖ := by
  have hae := (eLpNorm_eq_zero_iff (p := 2) (by norm_num)
    (f := slice (stopField τ (diff u v)) ω) (μ := Clock.spaceTime r)).mp hz
  unfold EventuallyEq at hae
  rw [spaceTime_eq,ae_restrict_iff' (measurable_fst measurableSet_Ioc)] at hae
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurable_fst measurableSet_Ioc),ae_restrict_of_ae hae]
    with p hp he
  exact short_point hb (Real.toNNReal_pos.mpr hp.1) ht
    (fun h => he ⟨hp.1, Real.toNNReal_le_iff_le_coe.mp h⟩)

end Unified.Couple.Lip
