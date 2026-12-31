import Unified.RenewEquation

/-! Localized mass bands work pathwise for arbitrary finite random initial
measures. These proofs reuse the Gaussian energy and the stable void lemmas. -/
open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Gaussian Unified.Stable Unified.Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ C : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

theorem WhiteEvolution.local_budget (h : WhiteEvolution W γ ξ X u) (hC : 0 ≤ C)
    (L R : ℕ) (T : ℝ≥0) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧
      (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (cap C T L ^ 2) ∧
      ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
        (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power u (2*γ) ω p ∂spaceTime T) ≤ A ω := by
  have ht : IsTest (test R) := test_smooth R
  obtain ⟨hL,he⟩ := h.equation _ ht
  let H := integrand γ u (fun p => test R p.2)
  have hH : PredictableField F H := predictable_integrand h.paths.predictable γ
    (ht.1.continuous.measurable.comp measurable_snd)
  obtain ⟨A,hm,hb,ha⟩ := walsh_clock W hH hL (cap_pos hC T L) T
  refine ⟨A,hm,hb,?_⟩
  filter_upwards [ha,he,h.paths.initial] with ω haw hew hinit
  intro low
  have hγ : 0 ≤ γ := le_trans (by norm_num) h.admissible.1
  refine (energy_core hγ u h.paths.predictable ω T R).trans (haw ?_)
  intro t ht'
  apply noise_lt_cap (ω := ω) hC hd ht' low
  rw [hinit]
  exact (hew.2 t).2.2.2

theorem WhiteEvolution.clock (h : WhiteEvolution W γ ξ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  choose A hm he hc using fun L R => h.local_budget hC L R T (hb R)
  refine finite_of_local_bounds T u (2*γ) h.paths.cadlag
    (ae_of_all _ fun ω => (measurable_power h.paths.predictable _ ω).aemeasurable)
    A hm (fun L => ⟨_, ENNReal.ofReal_lt_top, Eventually.of_forall (he L)⟩) ?_
  filter_upwards [ae_all_iff.mpr (fun L => ae_all_iff.mpr (hc L))] with ω hw
  exact fun L low => Eventually.of_forall (fun R => hw L R low)

theorem WhiteEvolution.global_clock (h : WhiteEvolution W γ ξ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

theorem JumpEvolution.no_large (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) (L R : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
      D.N ω (jumps T R (2 * band C T L) γ u ω) = 0 := by
  obtain ⟨I,hi,he⟩ := h.equation _ (test_smooth R)
  obtain ⟨j,hj,hj'⟩ := ucp_subsequence_one
    (f := fun n t ω => primitive a (D.N ω) (markField γ u (test R) ω) n t)
    (g := I) (T := T) (hi.isIntegral T 1 one_pos)
  filter_upwards [hj',he,h.paths.initial,D.finite_on_exhaustion,D.unit_atoms,D.positive_marks]
    with ω hw hew hinit hn ha hz
  intro low
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha,hz] with p hp hpos
  rintro ⟨ht,hlarge⟩
  apply hlarge.not_ge
  rw [← max_eq_left hpos.le]
  apply jump_bound (a := a) (N := D.N ω) (H := markField γ u (test R) ω)
    (fun n => (hn n).ne) hp (markField_measurable h.paths.predictable γ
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

theorem JumpEvolution.clock (h : JumpEvolution D γ ξ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 ≤ a.val*γ := mul_nonneg ha.le ((one_div_pos.mpr ha).le.trans h.admissible.1)
  have hp (L : ℕ) : 0 < 2 * band C T L := by
    have := cap_pos hC T L
    unfold band
    positivity
  filter_upwards [h.paths.cadlag,
    ae_all_iff.mpr (fun L => D.clock_of_void h.paths.predictable hj T (hp L)),
    ae_all_iff.mpr (fun L => ae_all_iff.mpr (fun R => h.no_large T L R hC (hb R)))]
    with ω hx hv hn
  obtain ⟨L,hl⟩ := below_some_level hx T
  exact hv L (fullJump_null _ _ _ _ _ _ (fun R => hn L R hl))

theorem JumpEvolution.global_clock (h : JumpEvolution D γ ξ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl
end Unified.Shift
