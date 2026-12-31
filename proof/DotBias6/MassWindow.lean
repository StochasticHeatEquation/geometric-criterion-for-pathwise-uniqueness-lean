import DotBias6.ReadClock
open MeasureTheory ProbabilityTheory Set Filter Topology Real SheTheorem Unified
open Unified.Local16 Unified.Couple Unified.Stable Unified.Stable.Laplace Unified.BridgeScale
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotBias6
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d c : ℝ} {s t T : ℝ≥0} {B : Set Ω}
  [F.IsComplete P] [F.IsRightContinuous]


theorem mass_bias_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    let Q := Bias.law P (ratio X Y d) T
    IsProbabilityMeasure Q ∧
    (∀ᵐ ω ∂Q, ∃ b : ℝ, 0 < b ∧ ∀ t ≤ T, b ≤ massDifference X Y ω t ∧
        b ≤ Function.leftLim (massDifference X Y ω) t) ∧
    ∀ s ≤ T, ∀ B : Set Ω, MeasurableSet[F s] B → ∀ r : ℝ, 0 ≤ r →
      Q (B ∩ {ω | ∃ t ∈ Icc s T, massDifference X Y ω t < r * massDifference X Y ω s}) ≤
        ENNReal.ofReal r * Q B := by
  intro Q
  let Z := ratio X Y d
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hv := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hy
  have hm := pinAt_martingale (ratio_martingale_l28 hA hx hy hu hv d) T
  have h0 : ∀ᵐ ω ∂P, pinAt Z T 0 ω = 1 := by
    rw [pinAt_eq (show (0:ℝ≥0) ≤ T from bot_le)]
    exact ratio_initial_l28 hx hy hd he
  have hc := ratio_paths_l28 hx hy d
  have hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => pinAt Z T t ω) :=
    hc.mono fun _ h => pinAt_cadlag h T
  have hn := pinAt_nonneg ho hd
  have hp := Bias.positive hm hn hc' h0 T
  have hpr := Bias.probability hm hn h0 T
  rw [pinAt_law] at hp hpr
  refine ⟨hpr,?_,?_⟩
  · have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hp,(ratio_paths_l28 hx hy 1).filter_mono hac.ae_le] with ω hw h
    obtain ⟨b,hb,hb'⟩ := hw
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using h
    have hl (t) (ht : t ≤ T) : b*d ≤ massDifference X Y ω t := by
      have h' := (hb' t ht).1
      rw [pinAt_eq ht] at h'
      exact (le_div_iff₀ hd).mp h'
    refine ⟨b*d,mul_pos hb hd,fun t ht => ⟨hl t ht,?_⟩⟩
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with rfl | ht'
    · rw [leftLim_eq_of_isBot (show IsBot (0:ℝ≥0) from isBot_bot)]
      exact hl _ ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht'⟩
    exact ge_of_tendsto (hk.tendsto_nhdsLT_leftLim t)
      (mem_of_superset (self_mem_nhdsWithin (s := Iio t)) fun u h => hl u ((show u < t from h).le.trans ht))
  · intro s hs B hB r hr
    have h := Bias.passage hm hn (hc'.mono fun _ h => h.isRightContinuous) hs hB hr
    rw [pinAt_law] at h
    refine le_trans ?_ h
    apply measure_mono
    rintro ω ⟨hb,t,ht,hw⟩
    refine ⟨hb,t,ht,?_⟩
    rw [pinAt_eq ht.2,pinAt_eq hs]
    rw [ratio,ratio,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hd).mpr hw

theorem marked_amplitude_finite_on_window
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) :
    ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, amplitudeClock a (relative A ξ γ X Y u v) 0 T ω < ∞ := by
  have hac : Bias.law P (ratio X Y d) T ≪ P := withDensity_absolutelyContinuous _ _
  have hpos := (mass_bias_on_window ha hA hξ hγ hx hy ho hd he).2.1
  filter_upwards [hpos,(gap_clock_l28 hA hx hy).filter_mono hac.ae_le,
    (ratio_paths_l28 hx hy 1).filter_mono hac.ae_le] with ω hw hg hc
  obtain ⟨b,hb,hl⟩ := hw
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  refine (relative_clock_bound a hk hb (fun t ht => (hl t ht).2)).trans_lt ?_
  exact ENNReal.div_lt_top (hg T).ne (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)).ne'

#print axioms mass_bias_on_window
#print axioms marked_amplitude_finite_on_window
end DotBias6
