import Unified.PoissonBudget
import Unified.PoissonLocalization
import SheTheorem.WalshMaximal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Topology.Order.Cadlag

/-! Maximal bounds for the compensated marked Poisson integral. Only the
generic countable Doob bound for conditional expectations is used here. -/
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ}

theorem MarkedPRM.process_maximal (D : MarkedPRM a P F) (h : MarkedPredictable F g)
    (hf : MemLp g 2 (P.prod (intensity a))) {M : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) (he : ∀ t, M t =ᵐ[P] D.process h hf t)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |M t ω|} ≤
      (∫⁻ z, ‖g z‖ₑ ^ 2 ∂P.prod (intensity a)) / (ENNReal.ofReal ε)^2 := by
  let X : Ω → ℝ := D.predictableIntegral h hf
  have h2 : Integrable (fun ω => X ω ^ 2) P :=
    (Lp.memLp (D.predictableIntegral h hf)).integrable_sq
  have hj (t) : ∀ᵐ ω ∂P, (D.process h hf t ω)^2 ≤ P[(fun ω=>X ω ^ 2)|F t] ω := by
    have h' := Integrable.norm_condExp_rpow_le (f:=X) (m:=F t) (μ:=P) (p:=2)
      (by norm_num) (by simpa [Real.rpow_two,Real.norm_eq_abs] using h2)
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at h'
    exact h'
  let q := fun n => min (denseSeq ℝ≥0 n) T
  let b : ℝ≥0 := ⟨ε^2,sq_nonneg ε⟩
  have hb := SheTheorem.doob_condExp_countableGrid (P:=P) (F:=F)
    _ h2 q T (fun _ => min_le_right _ _) b
  rw [← ENNReal.ofReal_pow hε.le, show ENNReal.ofReal (ε^2) = b from
    @ENNReal.ofReal_coe_nnreal b, ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.coe_ne_zero.mpr (show b ≠ 0 from ne_of_gt (by exact pow_pos hε 2))))
      (.inl ENNReal.coe_ne_top), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) (hb.trans ?_)
  · apply measure_mono_ae
    filter_upwards [hc,ae_all_iff.mpr fun n => he (q n),ae_all_iff.mpr fun n => hj (q n)]
      with ω hw hm hh
    rintro ⟨t,ht,hgt⟩
    have hx : ∀ᶠ u in 𝓝[>] t, ε < |M u ω| :=
      ((hw.isRightContinuous t).abs).eventually (lt_mem_nhds hgt)
    obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
    obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r from hr)
    have heq : ε < |M (q n) ω| := by
      rcases ht.eq_or_lt with e|e
      · rw [show q n = t from (min_eq_right (e ▸ hn.le : T ≤ denseSeq ℝ≥0 n)).trans e.symm]
        exact hgt
      · exact hr' ⟨lt_min hn e, (min_le_left _ _).trans_lt hn'⟩
    rw [hm n] at heq
    refine ⟨n, ?_⟩
    exact (pow_le_pow_left₀ hε.le heq.le 2).trans
      ((sq_abs _).le.trans ((hh n).trans (le_abs_self _)))
  · simp only [(show ∀ x : ℝ, |x^2| = x^2 from fun _ => abs_of_nonneg (sq_nonneg _)),X,D.predictable_isometry h hf]
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _=> sq_nonneg _)]
    exact le_of_eq (lintegral_congr fun p => by
      rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs])

theorem Localization.finite_on_horizon (L : Localization a P F g) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p in {q : Point | q.1 ≤ T}, ‖g (ω,p)‖ₑ ^ 2 ∂intensity a) < ∞ := by
  filter_upwards [L.cover T, ae_all_iff.mpr fun n =>
    (L.square n).integrable_sq.prod_right_ae] with ω hω hw
  obtain ⟨n,hn⟩ := hω
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ((hw n).integrableOn.hasFiniteIntegral)
  filter_upwards [ae_restrict_of_ae (no_fixed_time a 0),
    ae_restrict_mem (measurableSet_le measurable_fst measurable_const)] with p hp ht
  have hm : (ω,p) ∈ untilSet (L.seq n) :=
    ⟨lt_of_le_of_ne bot_le hp.symm, (WithTop.coe_le_coe.mpr ht).trans hn⟩
  simp only [stopped, indicator_of_mem hm,Real.eNorm_eq_ofReal_abs,abs_pow,
    ENNReal.ofReal_pow (abs_nonneg _)]

namespace MarkedPRM
variable (D : MarkedPRM a P F) (h : MarkedPredictable F g)
    {u : ℕ → Ω × Point → ℝ} (hu : ∀ n, MarkedPredictable F (u n))
    (h2 : ∀ n, MemLp (u n) 2 (P.prod (intensity a)))
    (hd : ∀ n p, |u n p| ≤ |g p|) (hl : ∀ p, Tendsto (fun n => u n p) atTop (𝓝 (g p)))

include hd hl in
theorem integral_dominated (hg : MemLp g 2 (P.prod (intensity a))) :
    Tendsto (fun n => D.predictableIntegral (hu n) (h2 n)) atTop
      (𝓝 (D.predictableIntegral h hg)) := by
  let ν := P.prod (intensity a)
  have hlim : Tendsto (fun n => ∫ p, (u n p - g p)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * g x ^ 2)
      (fun n => ((h2 n).sub hg).integrable_sq.1)
      (hg.integrable_sq.const_mul 4) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have he := pow_le_pow_left₀ (abs_nonneg _) (hd n p) 2
      simp only [sq_abs] at he
      nlinarith [sq_nonneg (u n p + g p)]
    · simpa using ((hl p).sub (tendsto_const_nhds (x := g p))).pow 2
  suffices Tendsto (fun n => (h2 n).toLp _) atTop (𝓝 (hg.toLp _)) from
    (D.integralL2.continuous.tendsto _).comp
      (tendsto_subtype_rng.mpr this :
        Tendsto (fun n => (⟨_,(hu n).mem_closure (h2 n)⟩ :
          (elementary a P F).topologicalClosure)) atTop (𝓝 ⟨_, h.mem_closure hg⟩))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simp only [Real.sqrt_zero] at hx
  apply hx.congr
  intro n
  have he : ‖(h2 n).toLp _ - hg.toLp _‖ ^ 2 = ∫ p, (u n p - g p)^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((h2 n).sub hg).coeFn_toLp] with p hp
    simp [hp,sq]
  change Real.sqrt (∫ p, (u n p - g p)^2 ∂ν) = _
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

omit m in
private theorem stop_bound {τ : Ω → WithTop ℝ≥0} {v : Ω × Point → ℝ}
    (hb : ∀ p, |v p| ≤ |g p|) (p) : |stopped τ v p| ≤ |stopped τ g p| := by
  simp only [stopped, indicator]
  split_ifs
  · exact hb _
  · exact le_rfl

include hl in
omit m in
private theorem stop_lim (τ : Ω → WithTop ℝ≥0) (p) :
    Tendsto (fun n => stopped τ (u n) p) atTop (𝓝 (stopped τ g p)) := by
  by_cases hp : p ∈ untilSet τ
  · simpa only [stopped,indicator_of_mem hp] using
      (show Tendsto (fun n => u n p) atTop (𝓝 (g p)) from hl p)
  · simp only [stopped,indicator_of_notMem hp]
    exact tendsto_const_nhds

include hd hl in
theorem process_dominated (hg : MemLp g 2 (P.prod (intensity a))) (t : ℝ≥0) :
    TendstoInMeasure P (fun n => D.process (hu n) (h2 n) t) atTop (D.process h hg t) := by
  let ht := isStoppingTime_const F t
  exact TendstoInMeasure.congr (fun n => (D.process_ae (hu n) (h2 n) t).symm)
    (D.process_ae h hg t).symm (tendstoInMeasure_of_tendsto_Lp
      (D.integral_dominated (h.stopped ht) (fun n => (hu n).stopped ht)
        (fun n => stopped_memLp ht (h2 n)) (fun n => stop_bound (hd n))
        (stop_lim hl _) (stopped_memLp ht hg)))

theorem agrees_localized (D : MarkedPRM a P F) (h : MarkedPredictable F g)
    (L : Localization a P F g) {u : ℕ → Ω × Point → ℝ}
    (hu : ∀ n, MarkedPredictable F (u n))
    (h2 : ∀ n, MemLp (u n) 2 (P.prod (intensity a)))
    (hd : ∀ n p, |u n p| ≤ |g p|) (hl : ∀ p, Tendsto (fun n => u n p) atTop (𝓝 (g p)))
    {I : ℝ≥0 → Ω → ℝ}
    (hi : ∀ t, TendstoInMeasure P (fun n => D.process (hu n) (h2 n) t) atTop (I t))
    (t : ℝ≥0) : I t =ᵐ[P] D.localized h L t := by
  obtain ⟨j,hj,hjω⟩ := (hi t).exists_seq_tendsto_ae
  have hpiece (n : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ L.seq n ω →
      I t ω = D.localized h L t ω := by
    have hx := D.process_dominated (h.stopped (L.stop n))
      (fun i => (hu (j i)).stopped (L.stop n))
      (fun i => stopped_memLp (L.stop n) (h2 (j i)))
      (fun i => stop_bound (hd (j i)))
      (fun p => (stop_lim hl (L.seq n) p).comp hj.tendsto_atTop) (L.square n) t
    obtain ⟨k,hk,hkω⟩ := hx.exists_seq_tendsto_ae
    filter_upwards [hjω, hkω, D.localized_agrees h L (L.stop n) (L.square n) t,
      ae_all_iff.mpr fun i => D.process_stopped_agrees (hu i) (h2 i) (L.stop n) t]
      with ω hy hz he hs
    intro ht
    rw [he ht]
    exact tendsto_nhds_unique (hy.comp hk.tendsto_atTop)
      (hz.congr' (Eventually.of_forall fun i => hs (j (k i)) ht))
  filter_upwards [L.cover t, ae_all_iff.mpr hpiece] with ω hc hw
  obtain ⟨n, hn⟩ := hc
  exact hw n hn

end MarkedPRM
end Unified.Stable
#print axioms Unified.Stable.MarkedPRM.process_maximal
#print axioms Unified.Stable.Localization.finite_on_horizon
#print axioms Unified.Stable.MarkedPRM.integral_dominated
#print axioms Unified.Stable.MarkedPRM.process_dominated
#print axioms Unified.Stable.MarkedPRM.agrees_localized
