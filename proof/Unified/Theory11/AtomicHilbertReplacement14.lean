import Unified.Theory11.AtomicHilbertSelection14

/-! Replacement for two fields on the same selected driver. -/
noncomputable section
set_option maxHeartbeats 2400000
open MeasureTheory Set Filter Unified.Tail Unified.Stable SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace SHEG14.Noise

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem clipped {A : Ω → ℝ≥0∞} (hm : Measurable A) (L d : ℝ≥0∞) :
    (∫⁻ ω, min 1 (A ω / L) ∂P) ≤ d / L + P {ω | d < A ω} := by
  let S := {ω | d < A ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hm
  calc
    _ ≤ ∫⁻ ω, d / L + S.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases hw : ω ∈ S
      · rw [indicator_of_mem hw]
        exact (min_le_left ..).trans le_add_self
      · rw [indicator_of_notMem hw,add_zero]
        exact (min_le_right ..).trans (ENNReal.div_le_div_right (le_of_not_gt hw) L)
    _ = _ := by
      rw [lintegral_add_left measurable_const,lintegral_indicator hS,
        setLIntegral_const,lintegral_const,measure_univ,mul_one,one_mul]

theorem risk_limit {L : ℝ≥0∞} (hl : L ≠ 0)
    {U : ℕ → ℝ≥0∞} {R : ℕ → ℝ≥0∞ → ℝ≥0∞}
    (h : ∀ n d, U n ≤ 3200 * (d / L + R n d))
    (hs : ∀ d, 0 < d → Tendsto (fun n => R n d) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => (not_lt_of_ge bot_le hx).elim, ?_⟩
  intro x hx
  have hd : Tendsto (fun d : ℝ≥0∞ => 3200 * (d/L + d)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun d : ℝ≥0∞ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ha := ENNReal.Tendsto.mul_const (b:=L⁻¹) hi (Or.inr (ENNReal.inv_ne_top.mpr hl))
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul (a:=(3200:ℝ≥0∞)) (ha.add hi) (Or.inr (by norm_num))
  have pos : ∀ᶠ d : ℝ≥0∞ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hdp,hdx⟩ := (pos.and (hd.eventually (gt_mem_nhds hx))).exists
  filter_upwards [(hs d hdp).eventually (gt_mem_nhds hdp)] with n hn
  exact lt_of_le_of_lt ((h n d).trans (mul_le_mul_right (add_le_add le_rfl (le_of_lt hn)) _)) hdx

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Index} {D : MarkedPRM α P F}

theorem compensated_sub {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (u : Compensated D g I) (v : Compensated D f J) :
    Compensated D (g - f) (I - J) := by
  have hn : LocalCost α P (-f) := by
    intro t
    simpa [spent,cost] using v.localCost t
  have hp : MarkedPredictable F (g - f) := Measurable.sub u.predictable v.predictable
  have hc : LocalCost α P (g - f) := by
    rw [sub_eq_add_neg]
    exact u.localCost.add hn u.predictable (Measurable.neg v.predictable)
  obtain ⟨L,hL,_⟩ := (D.exists_compensated_iff hp).mpr hc
  have sum : IsIntegral D (fun ω p => g (ω,p)) (L+J) := by
    simpa only [Pi.sub_apply, sub_add_cancel] using
      (Unified.Stable.IsIntegral.add (g:=g-f) (f:=f) hL.isIntegral v.isIntegral hc v.localCost hp v.predictable)
  have agree := sum.unique u.isIntegral
  apply IsIntegral.compensated _ hp hc
  apply hL.isIntegral.congr_path
  filter_upwards [agree] with ω he t
  exact eq_sub_iff_add_eq.mpr (he t)

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E} {w : ℝ → ℝ}
    {r T : ℝ≥0} {M N : ℝ≥0 → Ω → E}

theorem difference (j : Atomic b D w H T M) (k : Atomic b D w K T N) :
    Atomic b D w (H-K) T (M-N) := by
  refine ⟨fun t => (j.1 t).sub (k.1 t), fun ω => (j.2.1 ω).sub (k.2.1 ω), fun i => ?_⟩
  have eq : field w (component b (H-K) i) 0 T =
      field w (component b H i) 0 T - field w (component b K i) 0 T := by
    funext z
    by_cases hz : z.2.1 ∈ Ioc (0:ℝ≥0) T <;>
      simp [field,component,hz,inner_sub_right,sub_mul]
  rw [eq]
  simp only [Pi.sub_apply,inner_sub_right]
  exact compensated_sub (j.2.2 i) (k.2.2 i)

theorem atomic_second {n : ℕ} (hn : 0 < n) (α : Index) :
    Measurable (weight (atomic α hn)) ∧
    (∫⁻ z, ‖weight (atomic α hn) z‖ₑ ^ (2:ℕ) ∂marks α) ≤ 2 := by
  have hν : marks α (Ioi (threshold α n)) = 2 * (n:ℝ≥0∞)^2 := by
    rw [threshold_mass α hn, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  refine ⟨measurable_const.indicator measurableSet_Ioi,?_⟩
  simpa only [weight,atomic,one_div] using (mark_square α hn measurableSet_Ioi hν).le

end SHEG14.Noise

namespace Unified.Theory11
open SHEG14.Noise

variable {Ω ι E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Index} {D : MarkedPRM α P F} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {b : HilbertBasis ι ℝ E}
    {n : ℕ} {hn : 0 < n} {H K : ℝ≥0 → Ω → ℝ → E} {r T : ℝ≥0} {M N : ℝ≥0 → Ω → E}

theorem atomic_hilbert_integral (b : HilbertBasis ι ℝ E) (D : MarkedPRM α P F)
    (hn : 0 < n) (p : Pred F H) (hf : ∀ᵐ ω ∂P, Unified.Tail.clock 2 0 T H ω ≠ ∞) :
    ∃ M, Atomic b D (weight (atomic α hn)) H T M ∧
      Estimates P F M H T 2 1 (ENNReal.ofReal (stableConst 3200 2 1)) :=
  atomic_layer b D p hf hn

theorem atomic_hilbert_clock_maximum
    (j : Atomic b D (weight (atomic α hn)) H T M) (p : Pred F H)
    {G : Set Ω} (hG : MeasurableSet[F r] G) :
    (∫⁻ ω in G, maximum r T M ω ∂P) ≤
      6400 * ∫⁻ ω in G, Unified.Tail.clock 2 r T H ω ^ ((1:ℝ)/2) ∂P := by
  obtain ⟨hw,h2⟩ := atomic_second hn α
  have he : ENNReal.ofReal (stableConst 3200 2 1) = 6400 := by norm_num [stableConst]
  simpa only [ENNReal.rpow_one,he] using atomic_events j p hw h2 hG

theorem atomic_hilbert_replacement
    (j : Atomic b D (weight (atomic α hn)) H T M)
    (k : Atomic b D (weight (atomic α hn)) K T N) (p : Pred F H) (q : Pred F K)
    {G : Set Ω} (hG : MeasurableSet[F r] G) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ENNReal.ofReal l < maximum r T (M-N) ω}) ≤
      3200 * ∫⁻ ω in G, min 1 (Unified.Tail.clock 2 r T (H-K) ω / ENNReal.ofReal (l^2)) ∂P := by
  obtain ⟨hw,h2⟩ := atomic_second hn α
  exact atomic_tail (difference j k) (Measurable.sub p q) hw h2 hG hl

theorem atomic_hilbert_replacement_prob
    (j : Atomic b D (weight (atomic α hn)) H T M)
    (k : Atomic b D (weight (atomic α hn)) K T N) (p : Pred F H) (q : Pred F K)
    {l : ℝ} (hl : 0 < l) (d : ℝ≥0∞) :
    P {ω | ENNReal.ofReal l < maximum r T (M-N) ω} ≤
      3200 * (d / ENNReal.ofReal (l^2) + P {ω | d < Unified.Tail.clock 2 r T (H-K) ω}) := by
  have hh : Pred F (H-K) := Measurable.sub p q
  have h := atomic_hilbert_replacement j k p q (G:=univ) (r:=r) MeasurableSet.univ hl
  rw [univ_inter,Measure.restrict_univ] at h
  exact h.trans (mul_le_mul_right (clipped (hh.clock 2 r T) _ d) _)

end Unified.Theory11
