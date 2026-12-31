import Unified.DotTakeover.RSV.Generator

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

/-- No positivity of the test factors or unit bound is imposed. -/
structure BorelTests (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop where
  g_meas : Measurable g
  g_bdd : ∃ M : ℝ, ∀ t, ‖g t‖ ≤ M
  K_meas : Measurable (Function.uncurry K)
  K_bdd : ∃ M : ℝ, ∀ t s, ‖K t s‖ ≤ M
  symm : ∀ t s, K t s = K s t
  diag : ∀ t, K t t = 1

def fK (K : ℝ → ℝ → ℝ) (n : Measure ℝ) (t : ℝ) := ∫ s, K t s ∂n
def CK (K : ℝ → ℝ → ℝ) (n : Measure ℝ) := ∫ t, fK K n t ∂n
def linearTest (B g : ℝ → ℝ) : Test := fun z n => z * B z * (∫ t, g t ∂n)
def pairTest (B : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Test := fun z n => z * B z * CK K n

variable {g B : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {z ξ : ℝ}

theorem BorelTests.g_int (h : BorelTests g K) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable g μ := by
  obtain ⟨M,hM⟩ := h.g_bdd
  exact Integrable.of_bound h.g_meas.aestronglyMeasurable M (Eventually.of_forall hM)

theorem BorelTests.K_int (h : BorelTests g K) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (K t) μ := by
  obtain ⟨M,hM⟩ := h.K_bdd
  have hm : Measurable (K t) := h.K_meas.comp (measurable_const.prodMk measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall (hM t))

theorem BorelTests.f_int (h : BorelTests g K) (n μ : Measure ℝ)
    [IsFiniteMeasure n] [IsFiniteMeasure μ] : Integrable (fK K n) μ := by
  obtain ⟨M,hM⟩ := h.K_bdd
  have hm : StronglyMeasurable (fK K n) := h.K_meas.stronglyMeasurable.integral_prod_right'
  refine Integrable.of_bound hm.aestronglyMeasurable (M*n.real univ)
    (Eventually.of_forall fun t => ?_)
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (hM t))

theorem BorelTests.f_update (h : BorelTests g K) (n : Measure ℝ)
    [IsFiniteMeasure n] (hx : 0 ≤ ξ) (t s : ℝ) :
    fK K (update n t ξ) s = (fK K n s + ξ*K t s)/(1+ξ) := by
  rw [h.symm t s]
  exact update_integral hx t (h.K_int n s)

theorem BorelTests.C_update (h : BorelTests g K) (n : Measure ℝ)
    [IsProbabilityMeasure n] (hx : 0 ≤ ξ) (t : ℝ) :
    CK K (update n t ξ) = (CK K n + 2*ξ*fK K n t + ξ^2)/(1+ξ)^2 := by
  let := update_probability (n := n) hx t
  unfold CK
  rw [update_integral hx t (h.f_int (update n t ξ) n), h.f_update n hx, h.diag]
  simp_rw [h.f_update n hx]
  rw [integral_div, integral_add (h.f_int n n) ((h.K_int n t).const_mul ξ), integral_const_mul]
  change (((∫ s, fK K n s ∂n) + ξ * fK K n t) / (1 + ξ) +
    ξ * ((fK K n t + ξ * 1) / (1 + ξ))) / (1 + ξ) = _
  have hp : 0 < 1 + ξ := by positivity
  field_simp
  ring

theorem BorelTests.linear_profile (h : BorelTests g K) (n : Measure ℝ)
    [IsProbabilityMeasure n] (hz : 0 < z) (t : ℝ) :
    Profile (relative (linearTest B g) z n t) B z (∫ s, g s ∂n) (g t) 0 := by
  intro x hx
  rw [relative, linearTest, update_integral hx t (h.g_int n), factor]
  have hp : 0 < 1+x := by positivity
  field_simp
  ring

theorem BorelTests.pair_profile (h : BorelTests g K) (n : Measure ℝ)
    [IsProbabilityMeasure n] (hz : 0 < z) (t : ℝ) :
    Profile (relative (pairTest B K) z n t) B z (CK K n)
      (2*fK K n t-CK K n) (CK K n-2*fK K n t+1) := by
  intro x hx
  rw [relative, pairTest, h.C_update n hx, factor]
  have hp : 0 < 1+x := by positivity
  field_simp
  ring

/-- The original fixed pair of Theory08 is an instance. -/
theorem paper_tests : BorelTests Theory08.g Theory08.K := by
  refine ⟨by unfold Theory08.g; fun_prop, ⟨1, ?_⟩,
    by unfold Function.uncurry Theory08.K; fun_prop, ⟨1, K_bound⟩, K_symm, K_diag⟩
  intro t
  rw [Theory08.g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

end Unified.DotTakeover.RSV
