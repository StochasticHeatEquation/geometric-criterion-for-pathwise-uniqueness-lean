import Unified.StableClock
import Unified.PoissonUnit
import Unified.PoissonJump
import Unified.Ucp
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Stable
open Unified.Clock Unified.Gaussian
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {γ : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {D : MarkedPRM a P F}

/-- A concrete compensated integral convention. No global energy is required.
The limit is uniform on compact time intervals in outer probability. -/
def IsIntegral (D : MarkedPRM a P F) (H : Ω → Point → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |primitive a (D.N ω) (H ω) n t - I t ω|})
      atTop (𝓝 0)

def WeakIdentity (D : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (f : ℝ → ℝ) : Prop :=
  Integrable f (μ : Measure ℝ) ∧
  ∃ I, IsIntegral D (markField γ u f) I ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    Integrable f (X t ω : Measure ℝ) ∧
    Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
    IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
    pair (X t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s)
      + I t ω

structure Solution (D : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / a.val ≤ γ ∧ γ < 1
  nonzero : μ ≠ 0
  paths : Paths.PathData P F a.val μ X u
  equation : ∀ f, IsTest f → WeakIdentity D γ μ X u f

def band (C : ℝ) (T : ℝ≥0) (L : ℕ) := 1 + cap C T L * Real.sqrt 2

theorem Solution.no_large (h : Solution D γ μ X u) (T : ℝ≥0) (L R : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
      D.N ω (jumps T R (2 * band C T L) γ u ω) = 0 := by
  obtain ⟨_,I,hi,he⟩ := h.equation _ (test_smooth R)
  obtain ⟨j,hj,hj'⟩ := ucp_subsequence_one
    (f := fun n t ω => primitive a (D.N ω) (markField γ u (test R) ω) n t)
    (g := I) (T := T) (hi T 1 one_pos)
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
      exact (hew t).2.2.2)
    rw [abs_div,abs_of_pos h2,div_lt_iff₀ h2] at hv
    unfold band
    have ht1 := abs_le.mp (hk t ht')
    have ht2 := abs_lt.mp hv
    apply abs_le.mpr
    constructor <;> linarith
  · intro q
    exact mul_nonneg (mul_nonneg (test_nonneg _ _) (Real.rpow_nonneg (by positivity) _))
      (le_max_right _ _)

theorem Solution.clock (h : Solution D γ μ X u) (T : ℝ≥0) :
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

theorem Solution.global_clock (h : Solution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl


set_option maxHeartbeats 600000 in
theorem IsIntegral.unique {H : Ω → Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hi : IsIntegral D H I) (hj : IsIntegral D H J) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω := by
  have h (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, |I t ω - J t ω| ≤ ε := by
    rw [ae_iff]
    apply nonpos_iff_eq_zero.mp
    rw [← zero_add (0 : ℝ≥0∞)]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hi T _ (half_pos hε)).add (hj T _ (half_pos hε))) (Eventually.of_forall fun n => ?_)
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    by_contra hbad
    simp only [mem_union,mem_ofPred_eq,not_or] at hbad
    apply hω
    intro t ht
    have h₁ := abs_le.mp (le_of_not_gt (fun h => hbad.1 ⟨t,ht,h⟩))
    have h₂ := abs_le.mp (le_of_not_gt (fun h => hbad.2 ⟨t,ht,h⟩))
    apply abs_le.mpr
    constructor <;> linarith
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    ae_all_iff.mpr fun k : ℕ => h n (1 / ((k:ℝ)+1)) (by positivity)] with ω hw t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun k => hw n k t hn.le)) (abs_nonneg _)

end Unified.Stable
