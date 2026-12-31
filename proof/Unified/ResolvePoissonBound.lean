import Unified.ResolvePoisson

/-! A bounded weighted Poisson exponential is a true martingale up to the
specified horizon, without a deterministic bound on its accumulated cost. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ} {d : Ω → ℝ} {s t T : ℝ≥0}

namespace Laplace

def weight (a : Index) (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ) (d : Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) := Real.exp (-d ω - I t ω - area a g t ω)

omit m in
theorem weight_mul (a : Index) (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ)
    (d : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    weight a g I d t ω = Real.exp (-d ω) * density a g I t ω := by
  rw [weight,density,← Real.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
theorem weighted_martingale {Z : ℝ≥0 → Ω → ℝ} (h : Martingale Z F P)
    (hd : Measurable[F 0] d) (hd0 : ∀ᵐ ω ∂P, 0 ≤ d ω) :
    Martingale (fun t ω => Real.exp (-d ω) * Z t ω) F P := by
  let w := fun ω => Real.exp (-d ω)
  have hm (r : ℝ≥0) : Measurable[F r] w := hd.neg.exp.mono (F.mono bot_le) le_rfl
  have hw : ∀ᵐ ω ∂P, ‖w ω‖ ≤ (1:ℝ) := by
    filter_upwards [hd0] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω)
  have hi (r : ℝ≥0) : Integrable (w * Z r) P :=
    (h.integrable r).bdd_mul ((hm r).mono (F.le r) le_rfl).aestronglyMeasurable hw
  refine ⟨fun r => ((hm r).mul (h.stronglyAdapted r).measurable).stronglyMeasurable,?_⟩
  intro x y hxy
  exact (condExp_mul_of_stronglyMeasurable_left (hm x).stronglyMeasurable (hi y)
    (h.integrable y)).trans (EventuallyEq.rfl.mul (h.condExp_ae_eq hxy))

end Laplace
open Laplace

variable [F.IsComplete P]

theorem Compensated.weight_adapted (hi : Compensated D g I) (hd : Measurable[F 0] d) :
    Adapted F (weight a g I d) := by
  intro r
  have hm : Measurable[F r] (fun ω => Real.exp (-d ω)) := hd.neg.exp.mono (F.mono bot_le) le_rfl
  rw [show weight a g I d r = (fun ω => Real.exp (-d ω) * Laplace.density a g I r ω)
    from funext (weight_mul a g I d r)]
  exact hm.mul (hi.laplace_adapted r)

theorem Compensated.weight_zero (hi : Compensated D g I) (d : Ω → ℝ) :
    weight a g I d 0 =ᵐ[P] fun ω => Real.exp (-d ω) := by
  let u := trunc (exhaustion a) Nat.cast g
  have hlim : TendstoInMeasure P (fun n => D.value (u n) 0) atTop (I 0) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((D.canonical_iff g I).mpr hi.isIntegral 0 (ε/2) (half_pos hε)) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hw
    exact ⟨0,le_rfl,(half_lt_self hε).trans_le (by simpa [Real.dist_eq] using hw)⟩
  have hz (n) : D.value (u n) 0 =ᵐ[P] 0 := by
    have h := (canonical hi.predictable a).finite n
    exact (D.value_ae h 0).trans (D.process_zero h.pred h.square)
  obtain ⟨ns,_,hs⟩ := hlim.exists_seq_tendsto_ae
  filter_upwards [hs,ae_all_iff.mpr hz] with ω hw hw'
  have he : I 0 ω = 0 := tendsto_nhds_unique_of_eventuallyEq hw tendsto_const_nhds
    (Eventually.of_forall fun n => hw' (ns n))
  simp [weight,he,area_zero]

variable [F.IsRightContinuous]

theorem Compensated.weight_costStop (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (hd : Measurable[F 0] d) (hd0 : ∀ᵐ ω ∂P, 0 ≤ d ω) (n : ℕ) :
    Martingale (fun r ω => weight a g I d (min (costStop a g n ω) r) ω) F P := by
  simp_rw [weight_mul]
  exact weighted_martingale (hi.laplace_costStop hn n).1 hd hd0

theorem Compensated.weight_limit (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (hd : Measurable[F 0] d) (hd0 : ∀ᵐ ω ∂P, 0 ≤ d ω)
    (hb : ∀ᵐ ω ∂P, ∀ r ≤ T, weight a g I d r ω ≤ 1)
    (ht : t ≤ T) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, weight a g I d (min (costStop a g n ω) t) ω ∂P)
      atTop (𝓝 (∫ ω in A, weight a g I d t ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hi.weight_costStop hn hd hd0 n).integrable t).1.restrict)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_of_ae hb] with ω hw
    rw [weight,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hw _ ((min_le_right ..).trans ht)
  · filter_upwards [ae_restrict_of_ae (hi.localCost t)] with ω hw
    obtain ⟨i,hi'⟩ := ENNReal.exists_nat_gt hw.ne
    obtain ⟨j,hj⟩ := exists_nat_gt t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n hni hnj
    rw [min_eq_right (costStop_ge (hj.le.trans (Nat.cast_le.mpr hnj))
      (hi'.le.trans (Nat.cast_le.mpr hni)))]

theorem Compensated.weight_event (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (hd : Measurable[F 0] d) (hd0 : ∀ᵐ ω ∂P, 0 ≤ d ω)
    (hb : ∀ᵐ ω ∂P, ∀ r ≤ T, weight a g I d r ω ≤ 1)
    (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, weight a g I d t ω ∂P) = ∫ ω in A, weight a g I d s ω ∂P :=
  tendsto_nhds_unique_of_eventuallyEq (hi.weight_limit hn hd hd0 hb ht A)
    (hi.weight_limit hn hd hd0 hb (hst.trans ht) A)
    (Eventually.of_forall fun n => ((hi.weight_costStop hn hd hd0 n).setIntegral_eq hst hA).symm)

theorem Compensated.weight_initial (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (hd : Measurable[F 0] d) (hd0 : ∀ᵐ ω ∂P, 0 ≤ d ω)
    (hb : ∀ᵐ ω ∂P, ∀ r ≤ T, weight a g I d r ω ≤ 1)
    (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫ ω in A, weight a g I d t ω ∂P) = ∫ ω in A, Real.exp (-d ω) ∂P :=
  (hi.weight_event hn hd hd0 hb bot_le ht hA).trans
    (integral_congr_ae (ae_restrict_of_ae (hi.weight_zero d)))

end Unified.Stable
#print axioms Unified.Stable.Compensated.weight_adapted
#print axioms Unified.Stable.Compensated.weight_event
#print axioms Unified.Stable.Compensated.weight_initial
