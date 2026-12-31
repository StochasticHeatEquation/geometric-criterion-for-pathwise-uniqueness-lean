import Unified.BridgeCompensated

/-! A maximal estimate for general compensated integrals and dominated
convergence in probability under a pathwise cost bound. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}

theorem IsIntegral.risk_bound (hi : IsIntegral D (fun ω p ↦ g (ω,p)) I)
    (h : MarkedPredictable F g) (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    P {ω | ∃ t ≤ T, ε < |I t ω|} ≤ risk a P g T +
      (risk a P g T / (ENNReal.ofReal (ε/2/2))^2 + (2 * risk a P g T) / ENNReal.ofReal (ε/2/2)) := by
  let u := trunc (exhaustion a) Nat.cast g
  have hu : Approx a F g u := canonical h a
  have hs (n : ℕ) : risk a P (u n) T ≤ risk a P g T := by
    refine lintegral_mono fun ω ↦ min_le_min le_rfl (lintegral_mono fun p ↦ ?_)
    have hh : ‖u n (ω,p)‖ₑ ≤ ‖g (ω,p)‖ₑ := by
      simp only [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hu.dom n _)
    exact min_le_min (pow_le_pow_left₀ zero_le hh 2) hh
  have ht := (D.canonical_iff g I).mpr hi T _ (half_pos he)
  rw [← zero_add (risk a P g T + _)]
  refine ge_of_tendsto (ht.add tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans
    (add_le_add le_rfl ((D.value_bound (hu.finite n) T (half_pos he)).trans
      (add_le_add (hs n) (add_le_add (ENNReal.div_le_div_right (hs n) _)
        (ENNReal.div_le_div_right (mul_le_mul_right (hs n) 2) _))))))
  rintro ω ⟨t,ht',hh⟩
  by_cases hx : ε / 2 < |D.value (u n) t ω|
  · exact Or.inr ⟨t,ht',hx⟩
  refine Or.inl ⟨t,ht',?_⟩
  change ε / 2 < |D.value (u n) t ω - I t ω|
  rw [abs_sub_comm]
  linarith [abs_sub_abs_le_abs_sub (I t ω) (D.value (u n) t ω)]

variable {v : ℕ → Ω × Point → ℝ}

theorem risk_dominated (hg : LocalCost a P g) (hv : ∀ n, MarkedPredictable F (v n))
    (hb : ∀ n z, cost (v n z) ≤ 4 * cost (g z))
    (hl : ∀ z, Tendsto (fun n ↦ v n z) atTop (𝓝 0)) (T : ℝ≥0) :
    Tendsto (fun n ↦ risk a P (v n) T) atTop (𝓝 0) := by
  unfold risk
  have h0 : (0:ℝ≥0∞) = ∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun n => risk_meas (hv n) a T)
    (.of_forall fun _ => ae_of_all _ fun _ => min_le_left ..) (by simp) ?_
  filter_upwards [hg T] with ω hω
  have hs : Tendsto (fun n ↦ spent a (v n) ω T) atTop (𝓝 0) := by
    let μ := (intensity a).restrict {p : Point | p.1 ≤ T}
    have hz : (0:ℝ≥0∞) = ∫⁻ _ : Point, (0:ℝ≥0∞) ∂μ := by simp
    rw [hz]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun p => 4 * cost (g (ω,p)))
      (.of_forall fun n => cost_cont.measurable.comp
        ((hv n).measurable.comp (measurable_const.prodMk measurable_id)))
      (.of_forall fun n => ae_of_all _ fun p => hb n _) ?_ ?_
    · rw [lintegral_const_mul' _ _ (by norm_num)]
      exact ENNReal.mul_ne_top (by norm_num) hω.ne
    · filter_upwards with p
      simpa only [cost_zero] using! (cost_cont.tendsto _).comp (hl (ω,p))
  simpa only [min_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (1:ℝ≥0∞))).min hs

theorem IsIntegral.dominated_zero {J : ℕ → ℝ≥0 → Ω → ℝ}
    (hi : ∀ n, IsIntegral D (fun ω p ↦ v n (ω,p)) (J n))
    (hg : LocalCost a P g) (hv : ∀ n, MarkedPredictable F (v n))
    (hb : ∀ n z, cost (v n z) ≤ 4 * cost (g z))
    (hl : ∀ z, Tendsto (fun n ↦ v n z) atTop (𝓝 0))
    (T : ℝ≥0) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t ≤ T, ε < |J n t ω|}) atTop (𝓝 0) := by
  have hr := risk_dominated hg hv hb hl T
  have hp := (ENNReal.ofReal_pos.mpr (half_pos (half_pos he))).ne'
  have hupp := hr.add ((ENNReal.Tendsto.div_const hr (Or.inr (pow_ne_zero 2 hp))).add
    (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul hr
      (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞))) (Or.inr hp)))
  simp only [ENNReal.zero_div,mul_zero,add_zero] at hupp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp (fun _ ↦ bot_le)
    (fun n ↦ IsIntegral.risk_bound (hi n) (hv n) T he)

variable [F.IsComplete P] [F.IsRightContinuous] {f : Ω × Point → ℝ} {J : ℝ≥0 → Ω → ℝ}

theorem Compensated.add (hi : Compensated D g I) (hj : Compensated D f J) :
    Compensated D (g+f) (I+J) :=
  IsIntegral.compensated (g := g+f) (IsIntegral.add (g := g) (f := f) hi.isIntegral hj.isIntegral
    hi.localCost hj.localCost hi.predictable hj.predictable) (Measurable.add hi.predictable hj.predictable)
    (hi.localCost.add hj.localCost hi.predictable hj.predictable)

theorem Compensated.sub (hi : Compensated D g I) (hj : Compensated D f J) :
    Compensated D (g-f) (I-J) := by
  have hp : MarkedPredictable F (g-f) := Measurable.sub hi.predictable hj.predictable
  have hm : MarkedPredictable F (-f) := Measurable.neg hj.predictable
  have hn : LocalCost a P (-f) := by
    simpa only [LocalCost,spent,cost,Pi.neg_apply,Real.eNorm_eq_ofReal_abs,abs_neg] using hj.localCost
  have hc : LocalCost a P (g-f) := by
    rw [sub_eq_add_neg]
    exact hi.localCost.add hn hi.predictable hm
  obtain ⟨L,hl,_⟩ := (D.exists_compensated_iff hp).mpr hc
  have hs := hl.add hj
  rw [sub_add_cancel] at hs
  apply IsIntegral.compensated _ hp hc
  apply hl.isIntegral.congr_path
  filter_upwards [hi.unique hs] with ω hw t
  simp only [hw t,Pi.sub_apply,Pi.add_apply,add_sub_cancel_right]

theorem Compensated.dominated {K : ℕ → ℝ≥0 → Ω → ℝ}
    (hk : ∀ n, Compensated D (v n) (K n)) (hj : Compensated D f J)
    (hg : LocalCost a P g) (hb : ∀ n z, |v n z| ≤ |g z|)
    (hl : ∀ z, Tendsto (fun n ↦ v n z) atTop (𝓝 (f z))) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ K n T) atTop (J T) := by
  have hf (z) := le_of_tendsto (hl z).abs (Eventually.of_forall fun n ↦ hb n z)
  have hd (n) := (hk n).sub hj
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have ht := IsIntegral.dominated_zero (J := fun n ↦ K n - J) (v := fun n ↦ v n - f)
    (D := D) (fun n ↦ (hd n).isIntegral) hg (fun n ↦ (hd n).predictable)
    (fun n z ↦ cost_diff (hb n z) (hf z))
    (fun z ↦ by simpa only [sub_self] using! (hl z).sub (tendsto_const_nhds (x := f z)))
    T _ (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) ?_
  intro n
  apply measure_mono
  intro ω hw
  refine ⟨T,le_rfl,(half_lt_self hε).trans_le ?_⟩
  simpa only [mem_ofPred_eq,Real.dist_eq,Pi.sub_apply] using hw

end Unified.Stable
