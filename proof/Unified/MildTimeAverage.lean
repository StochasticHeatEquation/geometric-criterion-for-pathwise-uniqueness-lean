import Unified.MildAverage

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Paths.Process Ω}
    {T : ℝ≥0} {J : Test → Ω → ℝ}

/-- Approximate the remaining time from below, so sampled times approach from the right. -/
private def endpoint (T : ℝ≥0) (n : ℕ) : SimpleFunc ℝ ℝ :=
  (SimpleFunc.eapprox (fun s : ℝ => ENNReal.ofReal (T-s)) n).map
    (fun x => (T:ℝ) - x.toReal)

private theorem endpoint_right {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T) (n : ℕ) :
    s ≤ endpoint T n s ∧ endpoint T n s ∈ Ioc (0:ℝ) T := by
  let u := fun t : ℝ => ENNReal.ofReal (T-t)
  have hu : Measurable u := by unfold u; fun_prop
  have hle : SimpleFunc.eapprox u n s ≤ u s := by
    simpa only [SimpleFunc.iSup_eapprox_apply hu] using
      (le_iSup (fun k => SimpleFunc.eapprox u k s) n)
  have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := T-s)) hle
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)] at ht
  have hr : s ≤ endpoint T n s := le_sub_comm.mpr ht
  exact ⟨hr,hs.1.trans_le hr,sub_le_self _ ENNReal.toReal_nonneg⟩

private theorem endpoint_limit {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T) :
    Tendsto (fun n => endpoint T n s) atTop (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
    fun n => (endpoint_right hs n).1⟩
  have hu : Measurable (fun t : ℝ => ENNReal.ofReal (T-t)) := by fun_prop
  have ht := ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (SimpleFunc.tendsto_eapprox hu s)).const_sub (T:ℝ)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2),sub_sub_cancel] at ht
  exact ht

private theorem endpoint_dct {g : ℝ → ℝ} {B : ℝ}
    (hc : ∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt g (Ici s) s)
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ‖g s‖ ≤ B) :
    IntegrableOn g (Ioc (0:ℝ) T) volume ∧
    Tendsto (fun n => ∫ s in Ioc (0:ℝ) T, g (endpoint T n s)) atTop
      (𝓝 (∫ s in Ioc (0:ℝ) T, g s)) := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have hi : Integrable (fun _ => B) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hm (n : ℕ) : AEStronglyMeasurable (fun s => g (endpoint T n s)) μ :=
    ((endpoint T n).map g).measurable.aestronglyMeasurable
  have ht : ∀ᵐ s ∂μ, Tendsto (fun n => g (endpoint T n s)) atTop (𝓝 (g s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hc s hs).tendsto.comp (endpoint_limit hs)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm hi (fun n => ?_) ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb _ (endpoint_right hs n).2

theorem integrableOn_of_right_bounded {g : ℝ → ℝ} {B : ℝ}
    (hc : ∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt g (Ici s) s)
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ‖g s‖ ≤ B) : IntegrableOn g (Ioc (0:ℝ) T) volume :=
  (endpoint_dct hc hb).1

variable {K : ℝ → Test} {M : ℝ → Ω → ℝ} {C : ℝ}

private theorem endpoint_eq (T : ℝ≥0) (n : ℕ) {α : Type*} (G : ℝ → α → ℝ) (z : α) :
      (∫ s in Ioc (0:ℝ) T, (Ioc (0:ℝ) T).indicator G (endpoint T n s) z * 1) =
      ∫ s in Ioc (0:ℝ) T, G (endpoint T n s) z := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [indicator_of_mem (endpoint_right hs n).2, mul_one]

private theorem endpoint_average (op : Operator P X T J)
    (hk : ∀ s ∈ Ioc (0:ℝ) T, Measurable (K s))
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ∀ z, ‖K s z‖ ≤ C)
    (hm : ∀ s ∈ Ioc (0:ℝ) T, M s =ᵐ[P] J (K s)) (n : ℕ) :
    Good (fun z => ∫ s in Ioc (0:ℝ) T, K (endpoint T n s) z) ∧
    J (fun z => ∫ s in Ioc (0:ℝ) T, K (endpoint T n s) z) =ᵐ[P]
      fun ω => ∫ s in Ioc (0:ℝ) T, M (endpoint T n s) ω := by
  let A := Ioc (0:ℝ) T
  have hg (s : ℝ) : Good (A.indicator K s) := by
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs]
      exact ⟨hk s hs,C,hb s hs⟩
    · rw [indicator_of_notMem hs]
      exact ⟨measurable_const,0,fun _ => norm_zero.le⟩
  have he (s : ℝ) : A.indicator M s =ᵐ[P] J (A.indicator K s) := by
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs,indicator_of_mem hs]
      exact hm s hs
    · rw [indicator_of_notMem hs,indicator_of_notMem hs]
      exact op.zero.symm
  have hi : IntegrableOn (fun _ => (1:ℝ)) A volume := integrableOn_const measure_Ioc_lt_top.ne
  have h := op.finite_average hi hg he (endpoint T n)
  rw [← funext (endpoint_eq T n K), ← funext (endpoint_eq T n M)]
  exact h

theorem Operator.time_average (op : Operator P X T J)
    (hk : ∀ s ∈ Ioc (0:ℝ) T, Measurable (K s))
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ∀ z, ‖K s z‖ ≤ C)
    (hc : ∀ z, ∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => K r z) (Ici s) s)
    (hm : ∀ s ∈ Ioc (0:ℝ) T, M s =ᵐ[P] J (K s))
    (ha : ∀ᵐ ω ∂P, (∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => M r ω) (Ici s) s) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖M s ω‖ ≤ B) :
    Good (fun z => ∫ s in Ioc (0:ℝ) T, K s z) ∧
    J (fun z => ∫ s in Ioc (0:ℝ) T, K s z) =ᵐ[P] fun ω => ∫ s in Ioc (0:ℝ) T, M s ω := by
  have hq := endpoint_average op hk hb hm
  have ht := fun z => (endpoint_dct (hc z) (fun s hs => hb s hs z)).2
  have hi : IntegrableOn (fun _ => C) (Ioc (0:ℝ) T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hu (n : ℕ) (z : ℝ≥0 × ℝ) :
      ‖∫ s in Ioc (0:ℝ) T, K (endpoint T n s) z‖ ≤ ∫ _ in Ioc (0:ℝ) T, C := by
    apply norm_integral_le_of_norm_le hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb _ (endpoint_right hs n).2 z
  constructor
  · exact ⟨measurable_of_tendsto_metrizable (fun n => (hq n).1.1) (tendsto_pi_nhds.mpr ht),_,
      fun z => le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hu n z)⟩
  refine op.limit_ae (fun n => (hq n).1.1) hu ⟨?_,_,fun z =>
    le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hu n z)⟩ ht ?_
  · exact measurable_of_tendsto_metrizable (fun n => (hq n).1.1) (tendsto_pi_nhds.mpr ht)
  · filter_upwards [ha,ae_all_iff.mpr (fun n => (hq n).2)] with ω hω he
    obtain ⟨hmc,B,hmb⟩ := hω
    exact (endpoint_dct hmc hmb).2.congr' (Eventually.of_forall fun n => (he n).symm)

end Unified.Mild
