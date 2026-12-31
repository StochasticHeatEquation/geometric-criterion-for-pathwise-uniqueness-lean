import OB28LocalScaledGain

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

theorem growth_height_positive (ha : 1 < α) (ha' : α ≤ 2) (hg' : γ < 1) :
    0 < growthHeightExponent α γ := by
  have hp : 0 < α - α*γ := sub_pos.mpr (mul_lt_of_lt_one_right (by linarith) hg')
  exact div_pos (by linarith) (by positivity)

theorem growth_mono {ε H U V : ℝ} {z : OrderedCase P F α γ k c C J}
    (hu : 0 < U) (huv : U ≤ V) (h : growthOutput H ε U z) :
    growthOutput H ε V z := by
  letI := h.1
  refine ⟨h.1,h.2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))⟩
  intro w hw t ht
  have hn : 0 ≤ ((meshScale J : ℝ)+t)^H :=
    Real.rpow_nonneg (add_nonneg (meshScale J).coe_nonneg ht.1) _
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hu huv) hn).trans (hw t ht).1,
    (hw t ht).2.trans huv⟩

/-- Proposition 7.1 with the single stochastic input stated on the
length-two rescaled interval. No prefix, occupation, clock, maximal or
crossing input remains. -/
theorem ordered_growth_reduction {ρ H ε : ℝ}
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hr : growthHeightExponent α γ + ρ < 1)
    (hc : 0 < c) (hlt : c < C) (hH : growthHeightExponent α γ + 1/2 < H)
    (he : 0 < ε) (hlog : growthHeightExponent α γ + ρ < 1 →
      ScaledGain.{v} α γ (growthHeightExponent α γ) c C) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ᶠ J : ℕ in atTop, ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (z : OrderedCase P F α γ (growthHeightExponent α γ) c C J),
        z.ξ ≤ η → Set.Icc (-R) R ⊆ z.A →
        let Q := Bias.law P (ratio z.X z.Y z.d) 2
        IsProbabilityMeasure Q ∧ 1-ε ≤ Q.real {w |
          ∀ t ∈ Set.Icc 0 (1-(meshScale J : ℝ)),
          U⁻¹ * ((meshScale J : ℝ)+t)^H ≤ massDifference z.X z.Y w t.toNNReal ∧
            massDifference z.X z.Y w t.toNNReal ≤ U} := by
  have hk := growth_height_positive ha ha' hg'
  obtain ⟨U,hu,h⟩ := ordered_from_gain.{v} ⟨ha,ha',hg,hg'⟩ hc hlt hH he
    (gain_transfer hk.le hc (hlog hr))
  refine ⟨max 1 U,le_max_left ..,?_⟩
  filter_upwards [h] with J hj
  obtain ⟨η,R,hη,hR,hz⟩ := hj
  refine ⟨η,R,hη,hR,?_⟩
  intro Ω m P prob F fc fr z hξ hA
  exact growth_mono hu (le_max_right 1 U) (hz z hξ hA)

end SHEUnified.DC30
end
#check SHEUnified.DC30.growth_height_positive
#print axioms SHEUnified.DC30.growth_height_positive
#check SHEUnified.DC30.growth_mono
#print axioms SHEUnified.DC30.growth_mono
#check SHEUnified.DC30.ordered_growth_reduction
#print axioms SHEUnified.DC30.ordered_growth_reduction
