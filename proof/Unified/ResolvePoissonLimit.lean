import Unified.ResolvePoissonUI

/-! The capped-clock exponential identity for the actual compensated integral.
Truncated fields are used only in the proof. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ}

namespace Laplace

omit m in
theorem approx_nonneg (a : Index) (hn : ∀ z, 0 ≤ g z) (n : ℕ) (z : Ω × Point) :
    0 ≤ trunc (exhaustion a) Nat.cast g n z := by
  unfold trunc
  exact indicator_nonneg (fun p _ =>
    le_max_of_le_right (le_min (Nat.cast_nonneg _) (hn _))) _

theorem area_limit {u : ℕ → Ω × Point → ℝ} (hu : Approx a F g u) (h : MarkedPredictable F g)
    (hn : ∀ n z, 0 ≤ u n z) {t : ℝ≥0} {ω : Ω} (hf : spent a g ω t ≠ ∞) :
    Tendsto (fun n => area a (u n) t ω) atTop (𝓝 (area a g t ω)) := by
  have hc : Continuous psi := by unfold psi; fun_prop
  refine tendsto_integral_of_dominated_convergence _ ?_ (cost_int h hf) ?_ ?_
  · intro n
    exact (hc.measurable.comp ((hu.finite n).pred.measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun p => by
      have he := (psi_cost (hn n (ω,p))).trans (cost_mon (hu.dom n (ω,p)))
      simpa only [toReal_eNorm] using ENNReal.toReal_mono (cost_finite _) he
  · exact ae_of_all _ fun p => hc.continuousAt.tendsto.comp (hu.lim (ω,p))

variable [F.IsComplete P]

theorem set_limit (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z) {t : ℝ≥0}
    {K : ℝ≥0∞} (hk : K ≠ ∞) (hb : ∀ᵐ ω ∂P, spent a g ω t ≤ K) :
    Integrable (density a g I t) P ∧ ∀ B : Set Ω,
      Tendsto (fun n => ∫ ω in B, density a (trunc (exhaustion a) Nat.cast g n)
        (D.value (trunc (exhaustion a) Nat.cast g n)) t ω ∂P) atTop
          (𝓝 (∫ ω in B, density a g I t ω ∂P)) := by
  let u := trunc (exhaustion a) Nat.cast g
  have hu : Approx a F g u := canonical hi.predictable a
  have hn' := approx_nonneg a hn
  have hc (n) : ∀ᵐ ω ∂P, spent a (u n) ω t ≤ K := by
    filter_upwards [hb] with ω hw
    exact (lintegral_mono (fun p => cost_mon (hu.dom n (ω,p)))).trans hw
  have hui := density_ui D hu.finite hn' hk hc
  have hlim : TendstoInMeasure P (fun n => D.value (u n) t) atTop (I t) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((D.canonical_iff g I).mpr hi.isIntegral t (ε/2) (half_pos hε)) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hw
    exact ⟨t,le_rfl,(half_lt_self hε).trans_le (by simpa [Real.dist_eq] using hw)⟩
  let f (n : ℕ) := density a (u n) (D.value (u n)) t
  have hfi (n) : Integrable (f n) P := density_int D (hu.finite n) (hn' n) t
  have hm (n) := (hfi n).aestronglyMeasurable
  have he : TendstoInMeasure P f atTop (density a g I t) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
    intro ns hs
    obtain ⟨ms,hm',hw⟩ := (hlim.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms,hm',?_⟩
    filter_upwards [hw,hb] with ω hω hω'
    have ha := area_limit hu hi.predictable hn' (ne_top_of_le_ne_top hk hω')
    exact (hω.neg.sub (ha.comp (hs.tendsto_atTop.comp hm'.tendsto_atTop))).rexp
  have hj := hui.integrable_of_tendstoInMeasure he
  exact ⟨hj,tendsto_setIntegral_of_L1' _ (Eventually.of_forall hfi)
    (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hm
      (memLp_one_iff_integrable.mpr hj) hui.unifIntegrable he)⟩

end Laplace

open Laplace
variable [F.IsComplete P]

theorem Compensated.laplace_event (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    {s t : ℝ≥0} (hst : s ≤ t) {K : ℝ≥0∞} (hk : K ≠ ∞)
    (hb : ∀ᵐ ω ∂P, spent a g ω t ≤ K) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    (∫ ω in B, Laplace.density a g I t ω ∂P) = ∫ ω in B, Laplace.density a g I s ω ∂P := by
  have hs : ∀ᵐ ω ∂P, spent a g ω s ≤ K :=
    hb.mono fun ω hw => (spent_mono a g ω hst).trans hw
  exact tendsto_nhds_unique_of_eventuallyEq ((set_limit hi hn hk hb).2 B)
    ((set_limit hi hn hk hs).2 B) (Eventually.of_forall fun n =>
      finite_event D ((canonical hi.predictable a).finite n) (approx_nonneg a hn n) hst hB)

theorem Compensated.laplace (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    {t : ℝ≥0} {K : ℝ≥0∞} (hk : K ≠ ∞) (hb : ∀ᵐ ω ∂P, spent a g ω t ≤ K)
    {B : Set Ω} (hB : MeasurableSet[F 0] B) :
    (∫ ω in B, Real.exp (-I t ω - ∫ p in {p : Point | p.1 ≤ t},
      (Real.exp (-g (ω,p)) - 1 + g (ω,p)) ∂intensity a) ∂P) = P.real B :=
  tendsto_nhds_unique_of_eventuallyEq ((set_limit hi hn hk hb).2 B) tendsto_const_nhds
    (Eventually.of_forall fun n => finite_mean D ((canonical hi.predictable a).finite n)
      (approx_nonneg a hn n) t hB)

theorem Compensated.laplace_adapted (hi : Compensated D g I) :
    Adapted F (Laplace.density a g I) := by
  have he := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  intro t
  have hm : Measurable[F t] (I t) := by
    intro S hS
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
      (D.integral_adapted hi.localCost hi.predictable t hS)
    filter_upwards [he] with ω hw
    simp only [mem_preimage,hw t]
  exact (hm.neg.sub (area_adapted hi.predictable a t)).exp

theorem Compensated.laplace_martingale (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (hb : ∀ t, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᵐ ω ∂P, spent a g ω t ≤ K) :
    Martingale (Laplace.density a g I) F P := by
  have hint (t) : Integrable (Laplace.density a g I t) P := by
    obtain ⟨K,hk,h⟩ := hb t
    exact (set_limit hi hn hk h).1
  refine ⟨fun t => (hi.laplace_adapted t).stronglyMeasurable,?_⟩
  intro s t hst
  obtain ⟨K,hk,h⟩ := hb t
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) (fun _ hB _ =>
      (hi.laplace_event hn hst hk h hB).symm)
    (hi.laplace_adapted s).aestronglyMeasurable).symm

end Unified.Stable
