import R5Events
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Localized RegularizedBounds
def low (μ : FiniteMeasure ℝ) := heat μ (1/2) 0 / (2 * Real.exp 1)
def high (μ : FiniteMeasure ℝ) :=
  1 + (μ : Measure ℝ).real Set.univ * heatKernel 1 0

theorem low_pos {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0) : 0 < low μ := by
  refine div_pos ?_ (by positivity)
  unfold heat
  apply (integral_pos_iff_support_of_nonneg
    (fun z => heatKernel_nonneg _ _) (intK μ (by norm_num : (0:ℝ)<1/2) 0)).mpr
  have eq : Function.support (fun y => heatKernel (1/2) (0-y)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (heatKernel_pos (by norm_num : (0:ℝ)<1/2) _).ne'
  rw [eq]
  refine Measure.measure_univ_pos.mpr ?_
  intro h
  exact hμ (Subtype.ext h)

theorem high_pos (μ : FiniteMeasure ℝ) : 0 < high μ :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg measureReal_nonneg (heatKernel_nonneg _ _))

theorem lower (μ : FiniteMeasure ℝ) {u y : ℝ} (ht : 1 ≤ u) (ht' : u ≤ 2) (hy : |y| ≤ 1) :
    low μ ≤ heat μ u y := by
  have a := integral_mono (intK μ (by norm_num : (0:ℝ)<1/2) 0)
    ((intK μ (by linarith : 0 < u) y).const_mul (2*Real.exp 1)) (fun z => by
      refine (kernel_cmp (by norm_num : (0:ℝ)<1/2) (by linarith : 2*(1/2) ≤ u)
        (by nlinarith [sq_abs y, abs_nonneg y] : (0-y)^2 ≤ 1*u) z).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩) (Real.exp_pos _).le)
        (heatKernel_nonneg _ _))
  rw [integral_const_mul,mul_comm] at a
  exact (div_le_iff₀ (by positivity : 0 < 2*Real.exp 1)).mpr a

theorem upper (μ : FiniteMeasure ℝ) {u : ℝ} (ht : 1 ≤ u) (y : ℝ) :
    heat μ u y ≤ high μ := by
  have hu : 0 < u := by linarith
  have h : heatKernel u 0 ≤ heatKernel 1 0 := by
    simp only [heatKernel,ite_eq_left hu,ite_eq_left zero_lt_one,zero_pow (by norm_num : 2 ≠ 0),
      neg_zero,zero_div,Real.exp_zero,mul_one]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht))
  have b := integral_mono (intK μ hu y) (integrable_const (μ:=(μ:Measure ℝ)) (heatKernel 1 0))
    (fun z => (heatKernel_le_at_zero hu (y-z)).trans h)
  rw [integral_const, smul_eq_mul] at b
  exact b.trans (le_add_of_nonneg_left zero_le_one)

theorem means {μ : FiniteMeasure ℝ} {f : Paths.Field Ω} {α γ : ℝ}
    [F.IsRightContinuous] [F.IsComplete P] {d : Local16.ClockRoot.Driver P F α}
    {c : SHEClosed.Conditional.Scheme α}
    (sol : Local16.SchemePath d c γ μ U f)
    {u : ℝ} (ht : 1 < u) {D : ℝ} (hd : 0 < D) (y : ℝ) :
    Integrable (fun z => heat (U (u-1).toNNReal z) D y) P ∧
    (∫ z, heat (U (u-1).toNNReal z) D y ∂P) = heat μ (u-1+D) y := by
  have h := (Local16.regularized_bounds sol le_rfl).1.heat.projection
  have h0 : U 0 =ᵐ[P] fun _ => μ := by
    cases d with
    | white W => exact sol.data.initial
    | marked d => exact sol.data.initial
  obtain ⟨hi,he⟩ := h 0 (u-1) D y le_rfl (by linarith) hd
  simp only [zero_add, Real.toNNReal_zero] at hi he
  refine ⟨hi,?_⟩
  change (∫ z, HeatStart.evolve (U (u-1).toNNReal z) D y ∂P) = _
  rw [← integral_condExp (F.le 0), integral_congr_ae he]
  have a : (fun z => HeatStart.evolve (U 0 z) (u-1+D) y) =ᵐ[P]
      fun _ => HeatStart.evolve μ (u-1+D) y := h0.mono fun z hz => by simp [hz]
  rw [integral_congr_ae a,integral_const,probReal_univ,one_smul]
  rfl
#print axioms means
#print axioms low_pos
#print axioms lower
#print axioms upper
end RectangleScreen
