import Unified.RegularCoupling
import Mathlib.Probability.ConditionalProbability

/-! Localizing the energy stops to an initial event. The stopping times
remain in the original filtration. The integral bounds and eventual cover
are taken under the conditional probability. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Clock Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {ξ : Ω → FiniteMeasure ℝ}

omit m in
theorem limitStop_mono (ξ : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω)
    (j : ℝ) (ω : Ω) : Monotone (fun n => limitStop ξ u j n ω) := by
  intro n k hnk
  by_cases h : ((ξ ω).mass : ℝ) ≤ n
  · simp only [limitStop,ite_eq_left h,ite_eq_left (h.trans (Nat.cast_le.mpr hnk))]
    exact energyStop_mono _ hnk ω
  simp only [limitStop,ite_eq_right h]
  exact bot_le

theorem event_stops [IsProbabilityMeasure P] [F.IsRightContinuous]
    (hu : Paths.PredictableField F.predictable u) (hx : Measurable[F 0] ξ)
    {j : ℝ} (hj : 0 ≤ j)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u j ω p ∂spaceTime T) < ∞)
    {B : Set Ω} (hB : MeasurableSet[F 0] B) (hb : P B ≠ 0) (D : ℝ≥0) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ n ω, ω ∉ B → τ n ω = 0) ∧
      (∀ n, (∫⁻ p, source P[|B] (τ n) u j D p) < ∞) ∧
      ∀ᵐ ω ∂P[|B], ∀ᶠ n in atTop, (D : WithTop ℝ≥0) ≤ τ n ω := by
  have := cond_isProbabilityMeasure hb
  let τ (n : ℕ) := B.indicator (limitStop ξ u j n)
  have hτ := limitStop_time hx hu j
  refine ⟨τ,?_,fun n ω hw => indicator_of_notMem hw _,?_,?_⟩
  · intro n t
    have he : {ω | τ n ω ≤ (t : WithTop ℝ≥0)} =
        Bᶜ ∪ {ω | limitStop ξ u j n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      by_cases hw : ω ∈ B
      · simp [τ,hw]
      simp [τ,hw]
      exact WithTop.coe_le_coe.mpr bot_le
    rw [he]
    exact (F.mono (show 0 ≤ t from bot_le) _ hB).compl.union (hτ n t)
  · intro n
    refine lt_of_le_of_lt ?_ ((limitStop_bound (P:=P[|B]) hu hj (hτ n) D).trans_lt
      (by simp))
    apply lintegral_mono
    intro p
    unfold source
    by_cases hp : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ)
    · rw [indicator_of_mem hp,indicator_of_mem hp]
      apply lintegral_mono_set
      intro ω hw
      refine le_trans (show (p.1.toNNReal : WithTop ℝ≥0) ≤ τ n ω from hw) ?_
      by_cases hw' : ω ∈ B
      · exact (indicator_of_mem hw' _).le
      unfold τ
      rw [indicator_of_notMem hw']
      exact bot_le
    rw [indicator_of_notMem hp,indicator_of_notMem hp]
  · have hcover := limitStop_cover hu hj hc ξ D
    have ha : P[|B] ≪ P := cond_absolutelyContinuous
    filter_upwards [ha.ae_le hcover, ae_cond_mem (F.le 0 _ hB)] with ω hω hw
    obtain ⟨k,hk⟩ := hω
    filter_upwards [eventually_ge_atTop k] with n hn
    unfold τ
    rw [indicator_of_mem hw]
    exact hk.trans (limitStop_mono ξ u j ω hn)

end Unified.Regular
