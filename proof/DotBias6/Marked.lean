import DotBias6.Weak09
import DotBias6.ActualLow

/-! Specialization to the original ordered pair, a single marked PRM, and
the actual nonlinear relative coefficient, including the clock crossing atom. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Couple Unified.BridgeScale
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem weak_compensator
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    IsProbabilityMeasure Q ∧ ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
      Measurable[F.predictable.prod inferInstance] f →
      AEMeasurable (fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω) Q ∧
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ z, ENNReal.ofReal (1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1) * f (rearrange z)
          ∂Q.prod ((intensity a).restrict (before T)) := by
  intro R Z Q
  have hu := regularized_root_l28 ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hm := ratio_martingale_l28 hA hx hy hu (lower_root_l28 hξ hγ hx hy ho hu) d
  have hp := relative_driver_pred_l28 ha hx hy
  let τ := costStop a (driver R)
  have ht : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    costStop_stop hp a
  refine biased_poisson_compensator D hm (ratio_nonneg ho hd) (ratio_initial_l28 hx hy hd he)
    (ratio_paths_l28 hx hy d) (relative_pred_l28 ha hx hy) relative_nonneg ht ?_ ?_
  · filter_upwards [relative_under_bias_l28 hA hξ hγ hx hy hu ho hd he T] with ω hw t ht'
    have hf : amplitudeClock a R 0 T ω < ∞ := hw.1
    have hc : spent a (driver R) ω T < ∞ := by
      rw [← recover_clock a hp,ENNReal.mul_lt_top_iff] at hf
      rcases hf with h|h|h
      · exact h.2
      · exact ((ENNReal.inv_ne_zero.mpr (C_lt_top a).ne) h).elim
      · exact h.trans_lt ENNReal.zero_lt_top
    obtain ⟨k,hk⟩ := exists_nat_gt T
    obtain ⟨j,hj⟩ := ENNReal.exists_nat_gt hc.ne
    exact ⟨max k j,ht'.le.trans (costStop_ge (hk.le.trans (Nat.cast_le.mpr (le_max_left ..)))
      (hj.le.trans (Nat.cast_le.mpr (le_max_right ..))))⟩
  · intro n
    filter_upwards [relative_jumps_l28 hξ hγ hx hy ho d,ratio_paths_l28 hx hy 1]
      with ω hj hw p hp' hpos _ _ hleft
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hw
    have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
    rw [leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
      ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)] at hleft
    exact hj p hp' hpos ((div_pos_iff_of_pos_right hd).mp hleft)

theorem weak_entropy_clock
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G : ℝ}
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := fun t ω => (amplitudeClock a R 0 (min t T) ω).toReal
    let E := G + 1 / (a.val - 1)
    ∀ᵐ l : ℝ ∂volume, 1 < l → l < K-1 → ∀ θ : Ω → WithTop ℝ≥0,
      IsStoppingTime F θ → (∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) →
      (∀ᵐ ω ∂Q, ∀ t < (θ ω).untopA, log (Z t ω) < l) →
      EntropyThrough Q F Z θ E ∧
      (∀ ζ, IsStoppingTime F ζ → ζ ≤ θ →
        Integrable (fun ω => negLog (stoppedValue Z ζ ω)) Q ∧
        (∫ ω, negLog (stoppedValue Z ζ ω) ∂Q) ≤ 1 / exp 1) ∧
      Integrable (stoppedValue B θ) Q ∧ (∫ ω, stoppedValue B θ ω ∂Q) ≤ E / c₁ a := by
  intro R Z Q B E
  have H := stable_mass_change_l28 ha hA hξ hγ hx hy ho hd he T
  letI : IsProbabilityMeasure Q := H.probability
  filter_upwards [H.overshoot] with l hlevel hl hlK θ hs ht hpre
  have h := uniform_stopped_log_entropy H.density (ratio_nonneg ho hd) (ratio_paths_l28 hx hy d)
    (ratio_initial_l28 hx hy hd he) a.property.1 hl hlK hG (hlevel (zero_lt_one.trans hl)) hpre ht
  refine ⟨h.1,h.2,?_⟩
  exact entropy_clock_budget (Locally.of_prop H.martingale)
    (H.jumps.mono fun _ hω => hω.1) H.start H.constants.1
    (ae_of_all _ fun _ _ _ => ENNReal.toReal_nonneg)
    (ae_of_all _ fun ω t ht' => H.decomposition t ht' ω) hs ht h.1

theorem weak_low
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G : ℝ}
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) (hg : 0 < G) :
    LowConclusion P F (ratio X Y d) T a.val G K := by
  have h := stable_mass_change_l28 ha hA hξ hγ hx hy ho hd he T
  exact low_entropy h.density (ratio_nonneg ho hd) (ratio_paths_l28 hx hy d)
    (ratio_initial_l28 hx hy hd he) a.property.1 hg hG h.overshoot

theorem marked_mass_change
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let L := fun t => driftCorrected a Z R (min t T)
    let K := fun t ω => (amplitudeClock a R 0 (min t T) ω).toReal
    StableMassChange D X Y T Z Q R L K := by
  have ha : MeasurableSet A := hI.measurableSet
  exact stable_mass_change_l28 ha (hB a.property.2) hξ hx.range
    (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy) ho hd he T

#check @marked_mass_change
#print axioms marked_mass_change

theorem marked_compensator
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    IsProbabilityMeasure Q ∧ ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
      Measurable[F.predictable.prod inferInstance] f →
      AEMeasurable (fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω) Q ∧
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ z, ENNReal.ofReal (1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1) * f (rearrange z)
          ∂Q.prod ((intensity a).restrict (before T)) := by
  have ha : MeasurableSet A := hI.measurableSet
  exact weak_compensator ha (hB a.property.2) hξ hx.range
    (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy) ho hd he T

#check @marked_compensator
#print axioms marked_compensator

theorem marked_entropy_clock
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G : ℝ}
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) :
    let R := relative A ξ γ X Y u v
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := fun t ω => (amplitudeClock a R 0 (min t T) ω).toReal
    let E := G + 1 / (a.val - 1)
    ∀ᵐ l : ℝ ∂volume, 1 < l → l < K-1 → ∀ θ : Ω → WithTop ℝ≥0,
      IsStoppingTime F θ → (∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) →
      (∀ᵐ ω ∂Q, ∀ t < (θ ω).untopA, log (Z t ω) < l) →
      EntropyThrough Q F Z θ E ∧
      (∀ ζ, IsStoppingTime F ζ → ζ ≤ θ →
        Integrable (fun ω => negLog (stoppedValue Z ζ ω)) Q ∧
        (∫ ω, negLog (stoppedValue Z ζ ω) ∂Q) ≤ 1 / exp 1) ∧
      Integrable (stoppedValue B θ) Q ∧ (∫ ω, stoppedValue B θ ω ∂Q) ≤ E / c₁ a := by
  have ha : MeasurableSet A := hI.measurableSet
  exact weak_entropy_clock ha (hB a.property.2) hξ hx.range
    (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy) ho hd he T hG

#check @marked_entropy_clock
#print axioms marked_entropy_clock

theorem marked_low
    {hξ : 0 < ξ} {hI : A.OrdConnected} {hB : a.val < 2 → Bornology.IsBounded A}
    {hFull : a.val = 2 → A = univ}
    (hx : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) {K G : ℝ}
    (hG : (∫ ω, min K (log (ratio X Y d T ω)) ∂Bias.law P (ratio X Y d) T) < G) (hg : 0 < G) :
    LowConclusion P F (ratio X Y d) T a.val G K := by
  have ha : MeasurableSet A := hI.measurableSet
  exact weak_low ha (hB a.property.2) hξ hx.range
    (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy) ho hd he T hG hg

#check @marked_low
#print axioms marked_low

end DotBias6
