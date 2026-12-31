import Unified.LipMildBase

/-! Localized energy bounds and absence of excessive jumps for the
actual coefficient, following the cutoff argument of RenewClock. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Clock
variable {C : ℝ}
theorem WhiteEquation.local_budget (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (hC : 0 ≤ C)
    (L R : ℕ) (T : ℝ≥0) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧
      (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (cap C T L ^ 2) ∧
      ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
        (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power (amp b u) (2*1) ω p ∂spaceTime T) ≤ A ω := by
  have ht : IsTest (test R) := test_smooth R
  obtain ⟨_,hL,he⟩ := h.amp_equation hn _ ht
  let H := integrand 1 (amp b u) (fun p => test R p.2)
  have hH : PredictableField F H := predictable_integrand (amp_pred hb h.paths.predictable) 1
    (ht.1.continuous.measurable.comp measurable_snd)
  obtain ⟨A,hm,hbudget,ha⟩ := walsh_clock W hH hL (cap_pos hC T L) T
  refine ⟨A,hm,hbudget,?_⟩
  filter_upwards [ha,he,h.paths.initial] with ω haw hew hinit
  intro low
  have hγ : (0:ℝ) ≤ 1 := zero_le_one
  refine (energy_core hγ (amp b u) (amp_pred hb h.paths.predictable) ω T R).trans (haw ?_)
  intro t ht'
  apply noise_lt_cap (ω := ω) hC hd ht' low
  rw [hinit]
  exact (hew.2 t).2.2.2

theorem WhiteEquation.clock (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power (amp b u) (2*1) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hbound (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  choose A hm he hc using fun L R => h.local_budget hb hn hC L R T (hbound R)
  refine finite_of_local_bounds T (amp b u) (2*1) h.paths.cadlag
    (ae_of_all _ fun ω => (measurable_power (amp_pred hb h.paths.predictable) _ ω).aemeasurable)
    A hm (fun L => ⟨_, ENNReal.ofReal_lt_top, Eventually.of_forall (he L)⟩) ?_
  filter_upwards [ae_all_iff.mpr (fun L => ae_all_iff.mpr (hc L))] with ω hw
  exact fun L low => Eventually.of_forall (fun R => hw L R low)

theorem WhiteEquation.global_clock (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power (amp b u) (2*1) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock hb hn n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

omit [F.IsRightContinuous] in
theorem JumpEquation.no_large (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (L R : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
      D.N ω (jumps T R (2 * band C T L) 1 (amp b u) ω) = 0 := by
  obtain ⟨I,hi,he⟩ := h.amp_equation hn _ (test_smooth R)
  obtain ⟨j,hj,hj'⟩ := ucp_subsequence_one
    (f := fun n t ω => primitive a (D.N ω) (markField 1 (amp b u) (test R) ω) n t)
    (g := I) (T := T) (hi.isIntegral T 1 one_pos)
  filter_upwards [hj',he,h.paths.initial,D.finite_on_exhaustion,D.unit_atoms,D.positive_marks]
    with ω hw hew hinit hn ha hz
  intro low
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha,hz] with p hp hpos
  rintro ⟨ht,hlarge⟩
  apply hlarge.not_ge
  rw [← max_eq_left hpos.le]
  apply jump_bound (a := a) (N := D.N ω) (H := markField 1 (amp b u) (test R) ω)
    (fun n => (hn n).ne) hp (markField_measurable (amp_pred hb h.paths.predictable) 1
      (test_smooth R).1.continuous.measurable ω) _ ht.1 ht.2
  · intro hf
    obtain ⟨k,hk,hk'⟩ := (hw.and (hj.tendsto_atTop.eventually hf)).exists
    apply hk'
    intro t ht'
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hv := noise_lt_cap (v := I t ω / Real.sqrt 2) (ω := ω) hC hd ht' low (by
      rw [hinit,mul_div_cancel₀ _ h2.ne']
      exact (hew.2 t).2.2.2)
    rw [abs_div,abs_of_pos h2,div_lt_iff₀ h2] at hv
    unfold band
    have ht1 := abs_le.mp (hk t ht')
    have ht2 := abs_lt.mp hv
    apply abs_le.mpr
    constructor <;> linarith
  · intro q
    exact mul_nonneg (mul_nonneg (test_nonneg _ _) (Real.rpow_nonneg (by positivity) _))
      (le_max_right _ _)

omit [F.IsRightContinuous] in
theorem JumpEquation.clock (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power (amp b u) (a.val*1) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hbound (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 ≤ a.val*1 := mul_nonneg ha.le zero_le_one
  have hp (L : ℕ) : 0 < 2 * band C T L := by
    have := cap_pos hC T L
    unfold band
    positivity
  filter_upwards [h.paths.cadlag,
    ae_all_iff.mpr (fun L => D.clock_of_void (amp_pred hb h.paths.predictable) hj T (hp L)),
    ae_all_iff.mpr (fun L => ae_all_iff.mpr (fun R => h.no_large hb hn T L R hC (hbound R)))]
    with ω hx hv hn
  obtain ⟨L,hl⟩ := below_some_level hx T
  exact hv L (fullJump_null _ _ _ _ _ _ (fun R => hn L R hl))

omit [F.IsRightContinuous] in
theorem JumpEquation.global_clock (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power (amp b u) (a.val*1) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock hb hn n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl
end Unified.Couple
