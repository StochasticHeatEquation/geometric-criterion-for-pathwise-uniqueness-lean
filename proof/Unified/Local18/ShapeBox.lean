import Unified.Local18.BoxAccess
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A compact mass and shape parameter space for the *restricted*
initial measure. The full p₁₂₈ pairing is kept as a separate coordinate.
No upper bound on the mass of the full initial measure is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Filter Topology
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

def coreWindow (L : ℝ) := Icc (-radius (24*L^2)) (radius (24*L^2))

def coreCeiling (L : ℝ) := (1+24*L^2)^4 * L / heatKernel 128 0

def coreBox (L : ℝ) : Set FM :=
  {η | η.mass ≤ (coreCeiling L).toNNReal ∧ η (coreWindow L)ᶜ = 0} ∩
    {η | L⁻¹ / 2 ≤ (η.mass : ℝ) * heatKernel 1 0}

def shapeBox (L : ℝ) := coreBox L ×ˢ Icc 0 L

def shape (L : ℝ) (μ : FM) := (μ.restrict (coreWindow L), moment μ 128)

theorem shape_compact (L : ℝ) : IsCompact (shapeBox L) := by
  have h : IsCompact (coreWindow L) := isCompact_Icc
  have c : Continuous (fun η : FM => (η.mass : ℝ) * heatKernel 1 0) :=
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).mul continuous_const
  exact ((isCompact_setOfPred_finiteMeasure_le_of_isCompact (coreCeiling L).toNNReal h).inter_right
    (isClosed_le continuous_const c)).prod isCompact_Icc

theorem core_tail {L : ℝ} (hl : 0 < L) {μ : FM} (hm : μ ∈ box L) :
    moment (μ.restrict (coreWindow L)ᶜ) 1 ≤ L⁻¹ / 2 := by
  let ν := μ.restrict (coreWindow L)ᶜ
  have z : 0 ≤ 24*L^2 := by positivity
  have h : ∀ᵐ y ∂(ν : Measure ℝ), y ∈ (coreWindow L)ᶜ :=
    ae_restrict_mem (show MeasurableSet (coreWindow L)ᶜ from measurableSet_Icc.compl)
  have a : moment ν 1 * (1+24*L^2)^44 ≤ Real.sqrt 128 * moment ν 128 := by
    rw [moment, moment, ← integral_mul_const, ← integral_const_mul]
    exact integral_mono_ae ((kernel_integrable ν zero_lt_one).mul_const _)
      ((kernel_integrable ν (by norm_num : (0:ℝ) < 128)).const_mul _)
      (h.mono fun y hy => outside_kernel le_rfl (by norm_num) z
        (not_lt.mp fun e => hy (abs_le.mp e.le)))
  have b : Real.sqrt 128 * moment ν 128 ≤ 12 * L :=
    mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num))
      ((moment_restrict_le μ _ (by norm_num)).trans hm.2) (moment_nonneg ν _) (by norm_num)
  have u : 24*L^2 ≤ (1+24*L^2)^44 :=
    le_trans (by linarith : 24*L^2 ≤ (1+24*L^2)^1)
      (pow_le_pow_right₀ (by linarith) (by norm_num : (1:ℕ) ≤ 44))
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 24*L^2)).mp
  refine ((mul_le_mul_of_nonneg_left u (moment_nonneg ν 1)).trans (a.trans b)).trans_eq ?_
  field_simp
  ring

theorem core_mean {L : ℝ} (hl : 0 < L) {μ : FM} (hm : μ ∈ box L) :
    L⁻¹ / 2 ≤ moment (μ.restrict (coreWindow L)) 1 := by
  have e : moment (μ.restrict (coreWindow L)) 1 + moment (μ.restrict (coreWindow L)ᶜ) 1 =
      moment μ 1 := integral_add_compl (show MeasurableSet (coreWindow L) from measurableSet_Icc)
        (kernel_integrable μ zero_lt_one)
  linarith only [e, hm.1, core_tail hl hm]

theorem core_ceiling {L : ℝ} {μ : FM} (hm : μ ∈ box L) :
    ((μ.restrict (coreWindow L)).mass : ℝ) ≤ coreCeiling L := by
  let ν := μ.restrict (coreWindow L)
  have h : ∀ᵐ y ∂(ν : Measure ℝ), y ∈ coreWindow L :=
    ae_restrict_mem (show MeasurableSet (coreWindow L) from measurableSet_Icc)
  have e := integral_mono_ae (integrable_const (μ := (ν : Measure ℝ)) (heatKernel 128 0))
    ((kernel_integrable ν (by norm_num : (0:ℝ) < 128)).const_mul ((1+24*L^2)^4))
    (h.mono fun _ hy => inside_wide (by positivity : 0 ≤ 24*L^2) (abs_le.mpr hy))
  rw [integral_const, smul_eq_mul, integral_const_mul] at e
  rw [coreCeiling, le_div_iff₀ (heatKernel_pos (by norm_num) _)]
  exact e.trans (mul_le_mul_of_nonneg_left
    ((moment_restrict_le μ _ (by norm_num)).trans hm.2) (by positivity))

theorem shape_mem {L : ℝ} (hl : 0 < L) {μ : FM} (hm : μ ∈ box L) :
    shape L μ ∈ shapeBox L := by
  let ν := μ.restrict (coreWindow L)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,moment_nonneg μ _,hm.2⟩
  · exact NNReal.coe_le_coe.mp ((core_ceiling hm).trans (Real.le_coe_toNNReal _))
  · change μ.restrict (coreWindow L) (coreWindow L)ᶜ = 0
    rw [FiniteMeasure.restrict_apply _ _ (show MeasurableSet (coreWindow L)ᶜ from
      measurableSet_Icc.compl), compl_inter_self]
    simp
  have e := integral_mono (kernel_integrable ν zero_lt_one)
    (integrable_const (heatKernel 1 0)) (heatKernel_le_at_zero zero_lt_one)
  rw [integral_const, smul_eq_mul] at e
  exact (core_mean hl hm).trans e

end Unified.Local18
