import Unified.MildStableRisk

/-! Scale-invariant maximal inequality for the compensated marked integral.
The estimate uses only the capped pathwise cost, also on a past event. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}

private theorem quarter (x : ℝ≥0∞) :
    x + (x / ENNReal.ofReal (1/2/2)^2 + (2*x) / ENNReal.ofReal (1/2/2)) = 25*x := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  have he : (2:ℝ≥0∞)⁻¹ * 2⁻¹ = (2 * 2)⁻¹ := (ENNReal.mul_inv (by norm_num) (by norm_num)).symm
  simp only [ENNReal.ofReal_one,ENNReal.ofReal_ofNat,div_eq_mul_inv,one_mul,he,ENNReal.inv_pow,inv_inv]
  ring

theorem IsIntegral.tail (hi : IsIntegral D (fun ω p ↦ g (ω,p)) I)
    (h : MarkedPredictable F g) (T : ℝ≥0) {ℓ : ℝ} (hl : 0 < ℓ) :
    P {ω | ∃ s ≤ T, ℓ < |I s ω|} ≤ 25 * risk a P (fun z ↦ g z / ℓ) T := by
  let u := trunc (exhaustion a) Nat.cast g
  have hu : Approx a F g u := canonical h a
  let v := fun n z ↦ u n z / ℓ
  have hv (n) : SimpleWindow a F (v n) := by
    obtain ⟨A,hA⟩ := (hu.finite n).support
    obtain ⟨B,hB⟩ := (hu.finite n).bounded
    refine ⟨Measurable.div (hu.finite n).pred measurable_const,⟨B/ℓ,fun z ↦ ?_⟩,
      ⟨A,fun z hz ↦ by simp [v,hA z hz]⟩⟩
    unfold v
    rw [norm_div,Real.norm_of_nonneg hl.le]
    exact div_le_div_of_nonneg_right (hB z) hl.le
  have hb (n) : P {ω | ∃ s ≤ T, 1/2 < |D.value (v n) s ω|} ≤
      25 * risk a P (fun z ↦ g z / ℓ) T := by
    refine (D.value_bound (hv n) T (by norm_num : (0:ℝ) < 1/2)).trans ?_
    rw [quarter]
    apply mul_le_mul_right
    refine lintegral_mono fun ω ↦ min_le_min le_rfl (lintegral_mono fun p ↦ ?_)
    have hh : ‖v n (ω,p)‖ₑ ≤ ‖g (ω,p) / ℓ‖ₑ := by
      simp only [v,Real.eNorm_eq_ofReal_abs,abs_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hu.dom n _) (abs_nonneg _))
    exact min_le_min (pow_le_pow_left₀ zero_le hh 2) hh
  have ht := (D.canonical_iff g I).mpr hi T _ (half_pos hl)
  rw [← zero_add (25 * _)]
  refine ge_of_tendsto (ht.add tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add le_rfl (hb n)))
  rintro ω ⟨s,hs,hh⟩
  by_cases hx : ℓ/2 < |D.value (u n) s ω|
  · refine Or.inr ⟨s,hs,?_⟩
    have he : D.value (v n) s ω = D.value (u n) s ω / ℓ := by
      unfold MarkedPRM.value raw v
      rw [integral_div, integral_div, sub_div]
    rw [he,abs_div,abs_of_pos hl,lt_div_iff₀ hl]
    linarith
  refine Or.inl ⟨s,hs,?_⟩
  change ℓ / 2 < |D.value (u n) s ω - I s ω|
  rw [abs_sub_comm]
  linarith [abs_sub_abs_le_abs_sub (I s ω) (D.value (u n) s ω)]

theorem IsIntegral.mask (hi : IsIntegral D (fun ω p ↦ g (ω,p)) I) (G : Set Ω) :
    IsIntegral D (fun ω p ↦ (G ×ˢ univ).indicator g (ω,p)) (fun t ↦ G.indicator (I t)) := by
  apply (D.canonical_iff ((G ×ˢ univ).indicator g) _).mp
  intro T ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((D.canonical_iff g I).mpr hi T ε he) (fun _ ↦ bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨s,hs,hh⟩
  by_cases hw : ω ∈ G
  · refine ⟨s,hs,?_⟩
    simpa [MarkedPRM.value,raw,trunc,hw] using hh
  · simp [MarkedPRM.value,raw,trunc,hw] at hh
    exact (he.not_gt hh).elim

theorem IsIntegral.tail_mask (hi : IsIntegral D (fun ω p ↦ g (ω,p)) I)
    (h : MarkedPredictable F g) {r : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[F r] G)
    (hg : ∀ z, z.2.1 ≤ r → g z = 0) (T : ℝ≥0) {ℓ : ℝ} (hl : 0 < ℓ) :
    P (G ∩ {ω | ∃ s ≤ T, ℓ < |I s ω|}) ≤
      25 * ∫⁻ ω in G, min 1 (spent a (fun z ↦ g z / ℓ) ω T) ∂P := by
  have hp : MarkedPredictable F ((G ×ˢ univ).indicator g) := by
    have he : (G ×ˢ univ).indicator g = (futureSet r G).indicator g := by
      ext z
      by_cases hz : z.2.1 ≤ r
      · simp [indicator,hg z hz]
      · by_cases hw : z.1 ∈ G <;> simp [futureSet,not_le.mp hz,hw]
    rw [he]
    exact h.futureSet hG
  refine le_trans (measure_mono ?_) ((IsIntegral.tail (IsIntegral.mask hi G) hp T hl).trans ?_)
  · rintro ω ⟨hw,s,hs,hh⟩
    exact ⟨s,hs,by simpa [hw]⟩
  · rw [← lintegral_indicator (F.le r _ hG)]
    apply mul_le_mul_right
    apply lintegral_mono
    intro ω
    by_cases hw : ω ∈ G <;> simp [hw,spent]

theorem Compensated.tail_mask [F.IsComplete P] (hi : Compensated D g I)
    {r : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[F r] G)
    (hg : ∀ z, z.2.1 ≤ r → g z = 0) (T : ℝ≥0) {ℓ : ℝ} (hl : 0 < ℓ) :
    P (G ∩ {ω | ∃ s ≤ T, ℓ < |I s ω|}) ≤
      25 * ∫⁻ ω in G, min 1 (spent a (fun z ↦ g z / ℓ) ω T) ∂P :=
  IsIntegral.tail_mask hi.isIntegral hi.predictable hG hg T hl

end Unified.Stable
#print axioms Unified.Stable.IsIntegral.tail
#print axioms Unified.Stable.IsIntegral.tail_mask
#print axioms Unified.Stable.Compensated.tail_mask
