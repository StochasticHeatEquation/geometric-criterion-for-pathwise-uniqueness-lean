import Unified.Theory05.GridStop

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable {C D : ℝ} {a : Ω → ℝ}

theorem Bounded.meas (h : Bounded X q F P C) : Adapted F q := by
  intro u
  have he : q u = fun ω => X u ω ^ 2 - (X u ω ^ 2 - q u ω) := by funext ω; ring
  rw [he]
  exact ((h.hx.1 u).measurable.pow_const 2).sub (h.hs.1 u).measurable

def diff (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := X t ω - X s ω

def err (X q : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := diff X s t ω ^ 2 - diff q s t ω

theorem err_meas (h : Bounded X q F P C) (hst : s ≤ t) : Measurable[F t] (err X q s t) :=
  ((((h.hx.1 t).measurable.sub ((h.hx.1 s).measurable.mono (F.mono hst) le_rfl)).pow_const 2).sub
    ((h.meas t).sub ((h.meas s).mono (F.mono hst) le_rfl)))

theorem err_bound (h : Bounded X q F P C) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, |err X q s t ω| ≤ (2*C)^2 + 2*C := by
  filter_upwards [h.paths] with ω hw
  have hx := (abs_sub (X t ω) (X s ω)).trans (add_le_add (hw.2.2.2 t).1 (hw.2.2.2 s).1)
  have hq := (abs_sub (q t ω) (q s ω)).trans (add_le_add (hw.2.2.2 t).2 (hw.2.2.2 s).2)
  unfold err diff
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (sq_nonneg _),two_mul]
  exact add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) hq

variable [IsProbabilityMeasure P]

theorem center (hm : Martingale X F P) (hst : s ≤ t)
    (ha : Measurable[F s] a) (hb : ∀ᵐ ω ∂P, |a ω| ≤ D) :
    Integrable (fun ω => a ω * diff X s t ω) P ∧
    ∀ A, MeasurableSet[F s] A → (∫ ω in A, a ω * diff X s t ω ∂P) = 0 := by
  have hi : Integrable (diff X s t) P := (hm.integrable t).sub (hm.integrable s)
  have hj := hi.bdd_mul ((ha.mono (F.le s) le_rfl).aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs] using hb : ∀ᵐ ω ∂P, ‖a ω‖ ≤ D)
  have he : P[diff X s t | F s] =ᵐ[P] (fun _ => 0) := by
    filter_upwards [condExp_sub (hm.integrable t) (hm.integrable s) (F s),
      hm.condExp_ae_eq hst,hm.condExp_ae_eq (le_refl s)] with ω h e g
    change P[X t - X s | F s] ω = 0
    rw [h,Pi.sub_apply,e,g,sub_self]
  refine ⟨hj,fun A hA => ?_⟩
  rw [← setIntegral_condExp (F.le s) hj hA]
  have eq : P[a * diff X s t | F s] =ᵐ[P] (fun _ => 0) := by
    refine (condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hj hi).trans ?_
    filter_upwards [he] with ω e
    rw [Pi.mul_apply,e,mul_zero]
  exact (integral_congr_ae (ae_restrict_of_ae eq)).trans (integral_zero ..)

theorem residual_center (h : Bounded X q F P C) (hst : s ≤ t)
    (ha : Measurable[F s] a) (hb : ∀ᵐ ω ∂P, |a ω| ≤ D) :
    Integrable (fun ω => a ω * err X q s t ω) P ∧
    ∀ A, MeasurableSet[F s] A → (∫ ω in A, a ω * err X q s t ω ∂P) = 0 := by
  have hb' : ∀ᵐ ω ∂P, |2 * a ω * X s ω| ≤ 2*D*C := by
    filter_upwards [h.paths,hb] with ω hw hd
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by gcongr) (hw.2.2.2 s).1 (abs_nonneg _)
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans hd))
  obtain ⟨hi,hi'⟩ := center h.hs hst ha hb
  obtain ⟨hj,hj'⟩ := center (a := fun ω => 2 * a ω * X s ω) h.hx hst ((measurable_const.mul ha).mul (h.hx.1 s).measurable) hb'
  have he : (fun ω => a ω * err X q s t ω) = fun ω =>
      a ω * diff (fun u w => X u w ^ 2 - q u w) s t ω -
        2 * a ω * X s ω * diff X s t ω := by
    funext ω
    unfold err diff
    ring
  rw [he]
  refine ⟨hi.sub hj,fun A hA => ?_⟩
  rw [integral_sub hi.integrableOn hj.integrableOn,hi' A hA,hj' A hA,sub_zero]

#print axioms residual_center
end Theory05.Walsh.Grid
