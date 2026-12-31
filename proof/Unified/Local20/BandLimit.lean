import Unified.Local20.BandRisk

/-! Omitted mark bands vanish in L¹ for a fixed predictable Hilbert input.
The moment assumption is on the clock root only. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set Point}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {H : ℝ≥0 → Ω → ℝ → Hilbert} {M : ℝ≥0 → Ω → Hilbert}

def band (n : ℕ) : Set Point := {p | 1/((n:ℝ)+1) ≤ p.2.2 ∧ p.2.2 ≤ (n:ℝ)+1}

theorem band_meas (n : ℕ) : MeasurableSet (band n) :=
  (measurableSet_le measurable_const measurable_snd.snd).inter
    (measurableSet_le measurable_snd.snd measurable_const)

theorem band_eventually (p : Point) (h : 0 < p.2.2) :
    ∀ᶠ n in atTop, p ∈ band n := by
  have hl := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h))
  obtain ⟨N,hN⟩ := exists_nat_gt p.2.2
  filter_upwards [hl,eventually_ge_atTop N] with n hn hne
  have ht : (N:ℝ) ≤ n := Nat.cast_le.mpr hne
  exact ⟨hn.le, by linarith⟩

omit m in
theorem scaled_dom (H : ℝ≥0 → Ω → ℝ → Hilbert) (l : ℝ) (n : ℕ) (z : Ω × Point) :
    cost (scaledSlice H (band n)ᶜ l z) ≤ 4 * cost (scaledSlice H univ l z) := by
  by_cases h : z.2 ∈ band n
  · simp [scaledSlice,markedSlice,h]
  · have he : scaledSlice H (band n)ᶜ l z = scaledSlice H univ l z := by
      simp [scaledSlice,markedSlice,indicator,h]
    rw [he]
    exact le_mul_of_one_le_left zero_le (by norm_num)

omit m in
theorem scaled_zero (H : ℝ≥0 → Ω → ℝ → Hilbert) (l : ℝ) (z : Ω × Point) :
    Tendsto (fun n => scaledSlice H (band n)ᶜ l z) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : 0 < z.2.2.2
  · filter_upwards [band_eventually z.2 h] with n hn
    simp [scaledSlice,markedSlice,hn]
  · filter_upwards with n
    simp [scaledSlice,markedSlice,indicator,max_eq_right (not_lt.mp h)]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem risk_limit (p : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 H ω ≠ ∞)
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n => risk a P (scaledSlice H (band n)ᶜ l) 1) atTop (𝓝 0) := by
  have h : Tail.Pred F (fun s ω y => ‖H s ω y‖) :=
    p.comp (f := norm) continuous_norm.measurable
  have hfin (ω) : amplitudeClock a (amplitude H) 0 1 ω = Tail.clock a.val 0 1 H ω := by
    rw [show amplitude H = fun ω s y => ‖H s ω y‖ from rfl,
      amplitudeClock_eq a (fun s ω y => ‖H s ω y‖)]
    simp only [Tail.clock,eNorm_norm]
  have hg : LocalCost a P (scaledSlice H univ l) := by
    intro T
    filter_upwards [hf] with ω hω
    have ht (z : Ω × Point) (hz : 1 < z.2.1) : markedSlice (amplitude H) 0 1 univ z = 0 :=
      indicator_of_notMem (fun (hp : z.2 ∈ univ ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1) =>
        hz.not_ge hp.2.2) _
    refine (spent_half a _ ht T ω l).trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
    refine (spent_slice_le (H := amplitude H) h univ 0 1 ω hl).trans_lt ?_
    rw [hfin]
    exact ENNReal.mul_lt_top (Unified.BridgeScale.C_lt_top a)
      (ENNReal.div_lt_top hω (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl _)).ne')
  have hv (n) : MarkedPredictable F (scaledSlice H (band n)ᶜ l) :=
    Measurable.div (markedSlice_pred (H := amplitude H) h (band_meas n).compl 0 1) measurable_const
  exact risk_dominated hg hv (scaled_dom H l) (scaled_zero H l) 1

theorem omitted_L1 {Z : ℕ → ℝ≥0 → Ω → Hilbert}
    (p : Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 H ω ≠ ∞)
    (hc : (∫⁻ ω, Tail.clock a.val 0 1 H ω ^ (1/a.val) ∂P) < ∞)
    (j : ∀ n, Tail.Jump e D H 0 1 (band n)ᶜ (Z n)) :
    Tendsto (fun n => ∫⁻ ω, ‖Z n 1 ω‖ₑ ∂P) atTop (𝓝 0) := by
  refine jump_layer_limit a.property.1 (finiteConstant_lt_top a) (p.clock a.val 0 1) hc
    (fun n => (((j n).1 1).mono (F.le 1) le_rfl).eNorm) ?_ ?_
  · intro n l hl
    have ht := (j n).tail p (band_meas n).compl (G := univ) MeasurableSet.univ hl
    rw [univ_inter,Measure.restrict_univ] at ht
    refine (measure_mono ?_).trans ht
    intro ω hw
    have he : ‖Z n 1 ω‖ₑ ≤ Tail.peak (Tail.size (Z n)) 1 ω := le_iSup₂_of_le 1 le_rfl le_rfl
    exact lt_of_lt_of_le hw he
  · intro l hl
    have ht := ENNReal.Tendsto.const_mul (a := (400:ℝ≥0∞)) (risk_limit p hf hl)
      (Or.inr (by norm_num))
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => jump_risk (j n) hl)

end Unified.Local20.Band

#check Unified.Local20.Band.omitted_L1
#print axioms Unified.Local20.Band.band_eventually
#print axioms Unified.Local20.Band.risk_limit
#print axioms Unified.Local20.Band.omitted_L1
