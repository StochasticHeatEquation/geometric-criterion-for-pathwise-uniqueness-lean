import DotBias6.Compensator
import Unified.Local16.MassChange

/-! Specialization to the original ordered pair, a single marked PRM, and
the actual nonlinear relative coefficient, including the clock crossing atom. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Couple Unified.BridgeScale
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]

theorem mass_compensator
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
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
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1) hγ.2 hx
  have hm := ratio_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu) d
  have hp := relative_driver_pred ha hx hy
  let τ := costStop a (driver R)
  have ht : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    costStop_stop hp a
  refine biased_poisson_compensator D hm (ratio_nonneg ho hd) (ratio_initial hx hy hd he)
    (ratio_paths hx hy d) (relative_pred ha hx hy) relative_nonneg ht ?_ ?_
  · filter_upwards [relative_under_bias hA hξ hγ hx hy hu ho hd he T] with ω hw t ht'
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
    filter_upwards [relative_jumps hξ hγ hx hy ho d,ratio_paths hx hy 1]
      with ω hj hw p hp' hpos _ _ hleft
    have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hw
    have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
    rw [leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
      ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)] at hleft
    exact hj p hp' hpos ((div_pos_iff_of_pos_right hd).mp hleft)

#check @mass_compensator
#print axioms mass_compensator
#check @Unified.Local16.stable_mass_change
#print axioms Unified.Local16.stable_mass_change
end DotBias6
