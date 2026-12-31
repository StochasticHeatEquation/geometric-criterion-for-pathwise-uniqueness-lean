import Unified.Local18.WindowAlive

/-! Stop looking at the observation grid at the deterministic cut s.
The event up to that cut belongs to the past there. The event for the
whole step is only used as a subset. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def cut (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) (s : ℝ≥0) :=
  lives X a b R d j C g n ∩ ⋃ l : ℕ, ⋂ i : ℕ, {ω | g.time n i ≤ s →
    backwardWindow X a b R n (g.time n i) ω ≤ barrier d j C n - lag l}

theorem cut_meas (ad : Adapted F X) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) (s : ℝ≥0) :
    MeasurableSet[F (stepIndex n s)] (cut X a b R d j C g n s) := by
  have e := lives_meas ad a b R d j C g n
  refine (F.mono (index_mono n (show 0 ≤ s from bot_le)) _ e).inter
    (MeasurableSet.iUnion fun l => MeasurableSet.iInter fun i => ?_)
  by_cases h : g.time n i ≤ s
  · simp only [h,true_implies]
    apply F.mono (index_mono n h)
    rw [backward_read]
    exact measurableSet_le ((reading_meas measurableSet_Ioo _).comp (ad _)) measurable_const
  simp [h]

omit m in
theorem lives_cut (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) (s : ℝ≥0) :
    lives X a b R d j C g (n+1) ⊆ cut X a b R d j C g n s := by
  rw [lives]
  rintro ω ⟨h,k⟩
  obtain ⟨l,hl⟩ := mem_iUnion.mp k
  exact ⟨h,mem_iUnion.mpr ⟨l,mem_iInter.mpr fun i _ => mem_iInter.mp hl i⟩⟩

def slice (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ)
    (g : HeatGrid) (n : ℕ) (s : ℝ) :=
  ∫ ω in cut X a b R d j C g n s.toNNReal,
    heatRead (heatWindow a b R (n+1)) (stepTime n - s) (X (stepIndex n s.toNNReal) ω) ∂P

def fullSlice (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ)
    (g : HeatGrid) (n : ℕ) (s : ℝ) :=
  ∫ ω in cut X a b R d j C g n s.toNNReal, backwardWindow X a b R n s.toNNReal ω ∂P

theorem slice_lower (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ)
    (hi : IntegrableOn (slice P X a b R d j C g n) (Ioc 0 (stepTime n / 2))) :
    stepTime n / 2 * liveHeat P X (lives X a b R d j C g) a b R (n+1) ≤
      ∫ s in Ioc 0 (stepTime n / 2), slice P X a b R d j C g n s := by
  let m' := liveHeat P X (lives X a b R d j C g) a b R (n+1)
  have le (s : ℝ) (hs : s ∈ Ioc 0 (stepTime n / 2)) : m' ≤ slice P X a b R d j C g n s := by
    have h : (s.toNNReal:ℝ) ≤ stepTime n / 2 := by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2
    have e := earlier_mean p ad init fixed a b R n h (cut_meas ad a b R d j C g n s.toNNReal)
      (lives_cut X a b R d j C g n s.toNNReal)
    rw [Real.coe_toNNReal _ hs.1.le] at e
    exact e
  have h := setIntegral_mono_on (integrable_const m') hi measurableSet_Ioc le
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (half_pos (stepTime_pos n)).le,
    sub_zero] at h
  exact h

theorem slice_upper (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ)
    (hi : IntegrableOn (fullSlice P X a b R d j C g n) (Ioc 0 (stepTime n / 2))) :
    (∫ s in Ioc 0 (stepTime n / 2), fullSlice P X a b R d j C g n s) ≤
      stepTime n * liveHeat P X (lives X a b R d j C g) a b R n := by
  let m' := liveHeat P X (lives X a b R d j C g) a b R n
  have le (s : ℝ) (_ : s ∈ Ioc 0 (stepTime n / 2)) : fullSlice P X a b R d j C g n s ≤ m' := by
    have mart := window_martingale p ad init fixed a b R n (lives_meas ad a b R d j C g n)
    have e := mart.setIntegral_eq (show 0 ≤ s.toNNReal from bot_le) MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ,backward_start] at e
    refine le_trans ?_ e.symm.le
    have hi' := (window_martingale p ad init fixed a b R n
      (show MeasurableSet[F (stepIndex n 0)] univ from MeasurableSet.univ)).integrable s.toNNReal
    rw [Measure.restrict_univ] at hi'
    refine setIntegral_mono_set hi'.integrableOn ?_ (ae_of_all _ fun _ hw => hw.1)
    filter_upwards with ω
    unfold backwardWindow
    split_ifs
    · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
    exact measureReal_nonneg
  have h := setIntegral_mono_on hi (integrable_const m') measurableSet_Ioc le
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (half_pos (stepTime_pos n)).le,
    sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (half_le_self (stepTime_pos n).le)
    (liveHeat_nonneg _ _ _ _ _ _ _))

end Unified.Local18
