import DotBias6.Passage

/-! Uniform finite-index version of low entropy, including early indices.
The exceptional probability is independent of both the translate and its length. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

def remainder (G K : ℝ) := if 6 ≤ K then (G + 1 / exp 1) / (K/2) else 1

theorem remainder_tendsto {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (G : ℝ) :
    Tendsto (fun n => remainder G (k n)) atTop (𝓝 0) := by
  have hlim := (tendsto_const_nhds (x := 2 * (G + 1 / exp 1))).mul
    (tendsto_inv_atTop_zero.comp hk)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 6)] with n hn
  simp only [Function.comp_apply,remainder,if_pos hn,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

def lowConstant (α : ℝ) :=
  (1 + 1/(α-1)) * (1 + 1 / price (log 2 / 2))

theorem low_constants {α G : ℝ} (ha : 1 < α) (hg : 0 < G) :
    G + 1/(α-1) ≤ lowConstant α * (1+G) ∧
    (G + 1/(α-1)) / price (log 2 / 2) ≤ lowConstant α * (1+G) := by
  have hu : 0 < 1/(α-1) := one_div_pos.mpr (sub_pos.mpr ha)
  have hp : 0 < price (log 2 / 2) := price_pos (half_pos (Real.log_pos (by norm_num)))
  have hv : 0 < 1 / price (log 2 / 2) := one_div_pos.mpr hp
  have hh : G + 1/(α-1) ≤ (1+1/(α-1)) * (1+G) := by nlinarith [mul_pos hu hg]
  have hn : 0 ≤ (1+1/(α-1)) * (1+G) := by positivity
  unfold lowConstant
  constructor
  · exact hh.trans (by nlinarith [mul_nonneg hn hv.le])
  · rw [div_eq_mul_one_div (G + 1/(α-1)) (price (log 2 / 2))]
    exact (mul_le_mul_of_nonneg_right hh hv.le).trans (by nlinarith)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {G K α : ℝ}

theorem maximal_likelihood (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G)
    {l d ε : ℝ} (hl : 0 < l) (hlK : l+1 ≤ K)
    (hd : 0 < d) (hdε : d * exp l ≤ ε) :
    let Q := law P Z T
    Q.real {ω | ∃ t ≤ T, ε < d * Z t ω} ≤ (G + 1 / exp 1) / l := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  refine le_trans (measureReal_mono (μ := Q) ?_) (threshold_risk hm hn hc h0 hl hlK hG).2
  rintro ω ⟨t,ht,h⟩
  exact Or.inr ⟨t,ht,lt_of_mul_lt_mul_left (hdε.trans_lt h) hd.le⟩

theorem choose_stop (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (ha : 1 < α) (hg : 0 < G)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G)
    (hel : ∀ᵐ l : ℝ ∂volume, 0 < l → Eligible (law P Z T) Z T α l) :
    let Q := law P Z T
    ∃ θ : Ω → WithTop ℝ≥0, IsStoppingTime F θ ∧ (∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) ∧
      EntropyThrough Q F Z θ (G + 1 / (α-1)) ∧ Q.real (early θ T) ≤ remainder G K := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  by_cases hk : 6 ≤ K
  · obtain ⟨l,hl,he,hpre⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_pos volume
        (nonempty_Ioo.mpr (show K/2 < K/2+1 by linarith))).ne'
      (ae_restrict_of_ae (hel.and (strict_before hm hn hc h0 T)))
    obtain ⟨hl₁,hl₂⟩ := hl
    have hlo : 1 < l := by linarith
    have hhi : l < K-1 := by linarith
    have hrisk := threshold_risk hm hn hc h0 (zero_lt_one.trans hlo)
      (show l+1 ≤ K by linarith) hG
    have h := uniform_stopped_log_entropy hm hn hc h0 ha hlo hhi hG
      (he (zero_lt_one.trans hlo)) hpre (threshold_le Z T l)
    refine ⟨threshold Z T l, hrisk.1, threshold_le Z T l, h.1, ?_⟩
    rw [remainder,if_pos hk]
    exact ((measureReal_mono (μ := Q) subset_union_left).trans hrisk.2).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hl₁.le)
  · let θ : Ω → WithTop ℝ≥0 := fun _ => ↑(0 : ℝ≥0)
    refine ⟨θ,isStoppingTime_const F 0,fun _ => bot_le,?_,?_⟩
    · intro ζ _ hζ
      have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
      have hz : (fun ω => log (stoppedValue Z ζ ω)) =ᵐ[Q] (fun _ => 0) := by
        filter_upwards [h0.filter_mono hac.ae_le] with ω hw
        have hzero : ζ ω = ↑(0 : ℝ≥0) := (hζ ω).antisymm bot_le
        simp [stoppedValue,hzero,hw]
      refine ⟨(integrable_const (0:ℝ)).congr hz.symm,?_⟩
      rw [integral_congr_ae hz,integral_zero]
      exact add_nonneg hg.le (one_div_nonneg.mpr (sub_nonneg.mpr ha.le))
    · rw [remainder,if_neg hk]
      exact measureReal_le_one

theorem low_entropy (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (ha : 1 < α) (hg : 0 < G)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G)
    (hel : ∀ᵐ l : ℝ ∂volume, 0 < l → Eligible (law P Z T) Z T α l) :
    let Q := law P Z T
    ∃ θ : Ω → WithTop ℝ≥0, IsStoppingTime F θ ∧ (∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) ∧
      IsProbabilityMeasure (stopLaw P Z θ) ∧
      (∀ A, MeasurableSet A → |(stopLaw P Z θ).real A - Q.real A| ≤ remainder G K) ∧
      Monotone (H Q Z θ) ∧ H Q Z θ T ≤ lowConstant α * (1+G) ∧
      (∀ s, Integrable (fun ω => stoppedProcess Z θ s ω * log (stoppedProcess Z θ s ω)) P ∧
        H Q Z θ s = ∫ ω, stoppedProcess Z θ s ω * log (stoppedProcess Z θ s ω) ∂P) ∧
      ∀ v c : ℝ, 0 ≤ v → (∀ t ∈ Icc (5/4:ℝ) (3/2), t+c+v ≤ (T:ℝ)) →
        oscAverage Q Z c v ≤ ENNReal.ofReal (lowConstant α * (1+G) * v + remainder G K / 4) := by
  intro Q
  obtain ⟨θ,hs,ht,he,hr⟩ := choose_stop hm hn hc h0 ha hg hG hel
  have h := entropy_curve hm hn hc h0 hs ht he
  have hC := low_constants ha hg
  refine ⟨θ,hs,ht,stop_probability hm hn hc h0 hs ht,
    fun A hA => (stop_tv hm hn hc h0 hs ht hA).trans hr,h.1,
    (h.2 T).2.1.trans hC.1,fun s => (h.2 s).2.2,?_⟩
  intro v c hv hcv
  refine (translated_log_osc hm hn hc h0 hs ht he hv hcv).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_div_assoc, mul_comm v]
  exact add_le_add (mul_le_mul_of_nonneg_right hC.2 hv)
    (div_le_div_of_nonneg_right hr (by norm_num))

#check @low_entropy
#print axioms remainder_tendsto
#print axioms maximal_likelihood
#print axioms choose_stop
#print axioms low_entropy
end DotBias6
