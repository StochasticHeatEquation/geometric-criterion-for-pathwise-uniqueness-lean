import Unified.ResolvePoissonLimit
import Unified.MildRestart
import Unified.MildStableRisk
import Mathlib.Probability.Process.LocalProperty

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.Laplace
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Time cap and cost cap at the same level, using the existing square-clock stopping time. -/
def rootCost (x : ℝ) := Real.sqrt (cost x).toReal
def costStop (a : Index) (g : Ω × Point → ℝ) (n : ℕ) :=
  Localization.crossing a (rootCost ∘ g) n

theorem rootCost_sq (x : ℝ) : ‖rootCost x‖ₑ ^ 2 = cost x := by
  rw [rootCost,← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (cost_finite _)]

omit m in
theorem costStop_eq (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (ω : Ω) :
    costStop a g n ω = sInf {t : ℝ≥0 | t = n ∨ (n : ℝ≥0∞) < spent a g ω t} := by
  simp only [costStop,Localization.crossing,Localization.energy,Function.comp_apply,
    rootCost_sq,spent]

theorem costStop_stop [F.IsRightContinuous] (h : MarkedPredictable F g) (a : Index) (n : ℕ) :
    IsStoppingTime F (fun ω => (costStop a g n ω : WithTop ℝ≥0)) := by
  have hr : Measurable rootCost := cost_cont.measurable.ennreal_toReal.sqrt
  have hh : MarkedPredictable F (rootCost ∘ g) := hr.comp h
  exact Localization.crossing_stop hh a n

omit m in
theorem costStop_le (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (ω : Ω) :
    costStop a g n ω ≤ (n : ℝ≥0) := by
  rw [costStop_eq]
  exact csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

omit m in
theorem costStop_mono (a : Index) (g : Ω × Point → ℝ) (ω : Ω) :
    Monotone (fun n => costStop a g n ω) := by
  intro n k hnk
  dsimp only
  rw [costStop_eq a g k]
  refine le_csInf ⟨(k : ℝ≥0),Or.inl rfl⟩ ?_
  rintro t (rfl|ht)
  · exact (costStop_le a g n ω).trans (Nat.cast_le.mpr hnk)
  rw [costStop_eq]
  exact csInf_le (OrderBot.bddBelow _) (Or.inr (lt_of_le_of_lt (Nat.cast_le.mpr hnk) ht))

theorem costStop_ge {n : ℕ} {t : ℝ≥0} {ω : Ω} (ht : t ≤ n) (hc : spent a g ω t ≤ n) :
    t ≤ costStop a g n ω := by
  rw [costStop_eq]
  refine le_csInf ⟨(n : ℝ≥0),Or.inl rfl⟩ ?_
  rintro s (rfl|hs)
  · exact ht
  exact le_of_not_gt fun h => hs.not_ge ((spent_mono a g ω h.le).trans hc)

omit m in
theorem costStop_bound (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (ω : Ω) :
    spent a g ω (costStop a g n ω) ≤ n := by
  have h := Localization.crossing_bound a (rootCost ∘ g) n ω
  refine le_trans ?_ h
  erw [spent,← lintegral_indicator (before_meas _)]
  apply lintegral_mono_ae
  filter_upwards [no_fixed_time a 0] with p hp
  have ht : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
  by_cases hx : p ∈ before (costStop a g n ω)
  · have he : (ω,p) ∈ untilSet (fun ξ => (costStop a g n ξ : WithTop ℝ≥0)) :=
      ⟨ht,WithTop.coe_le_coe.mpr hx⟩
    erw [indicator_of_mem hx,stopped,indicator_of_mem he,Function.comp_apply,rootCost_sq]
  · erw [indicator_of_notMem hx]
    exact bot_le

omit [IsProbabilityMeasure P] in
theorem costStop_localizes [F.IsRightContinuous] (h : MarkedPredictable F g)
    (hc : LocalCost a P g) :
    IsLocalizingSequence F (fun n ω => (costStop a g n ω : WithTop ℝ≥0)) P where
  isStoppingTime := costStop_stop h a
  mono := ae_of_all _ fun ω _ _ hnk => WithTop.coe_le_coe.mpr (costStop_mono a g ω hnk)
  tendsto_top := by
    filter_upwards [ae_all_iff.mpr (fun k : ℕ => hc k)] with ω hw
    apply WithTop.tendsto_coe_atTop.comp
    change Tendsto (fun n => costStop a g n ω) atTop atTop
    apply tendsto_atTop.2
    intro t
    obtain ⟨k,hk⟩ := exists_nat_gt t
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt (hw k).ne
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hn'
    exact hk.le.trans (costStop_ge (Nat.cast_le.mpr hn)
      (hj.le.trans (Nat.cast_le.mpr hn')))

omit m in
theorem before_stop (τ : Ω → ℝ≥0) (g : Ω × Point → ℝ) (ω : Ω)
    {E : Type*} [Zero E] (φ : ℝ → E) (h0 : φ 0 = 0) :
    (fun p => φ ((g - (later τ).indicator g) (ω,p))) =
      (before (τ ω)).indicator (fun p => φ (g (ω,p))) := by
  ext p
  by_cases h : p.1 ≤ τ ω <;> simp [indicator,before,later,h,← not_le,h0]

omit m in
theorem spent_stop (a : Index) (τ : Ω → ℝ≥0) (g : Ω × Point → ℝ) (ω : Ω) (t : ℝ≥0) :
    spent a (g - (later τ).indicator g) ω t = spent a g ω (min (τ ω) t) := by
  rw [spent,before_stop τ g ω cost cost_zero,lintegral_indicator (before_meas _),
    Measure.restrict_restrict (before_meas _),spent]
  simp only [before,le_min_iff,ofPred_and]

omit m in
theorem area_stop (a : Index) (τ : Ω → ℝ≥0) (g : Ω × Point → ℝ) (ω : Ω) (t : ℝ≥0) :
    area a (g - (later τ).indicator g) t ω = area a g (min (τ ω) t) ω := by
  rw [area,before_stop τ g ω psi psi_zero,integral_indicator (before_meas _),
    Measure.restrict_restrict (before_meas _),area]
  simp only [before,le_min_iff,ofPred_and]

end Unified.Stable.Laplace
