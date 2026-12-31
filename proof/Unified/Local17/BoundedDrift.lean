import Unified.Local17.WeightMean

/-! The three off-box estimates only need to be supplied at large Z.
For bounded Z one common box works for all drift exponents. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem ratio_box {τ L ε : ℝ} (ht : 0 < τ) (hl : 0 < L) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ box Y Z M, τ ≤ Y μ → Z μ ≤ L → Z μ ≤ ε * Y μ := by
  let M := max (L/ε) (ε*τ)⁻¹
  have hp : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M,hp,fun μ out y z => ?_⟩
  by_contra! gt
  apply out
  constructor
  · exact ((le_div_iff₀' he).mpr (gt.le.trans z)).trans (le_max_left _ _)
  · have e : M⁻¹ ≤ ε*τ := by
      have a := inv_anti₀ (by positivity : 0 < (ε*τ)⁻¹)
        (show (ε*τ)⁻¹ ≤ M from le_max_right _ _)
      rwa [inv_inv] at a
    exact e.trans ((mul_le_mul_of_nonneg_left y he.le).trans gt.le)

theorem bounded_drift {K : Law} {k b L α : ℝ}
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (heat : ∀ μ, heatRead K b μ)
    (gate : survivalGate K k b) (hl : 0 < L) (ha : 0 < α) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ box Y Z M, Z μ ≤ L → ∀ u ∈ Icc (1/8:ℝ) (3/8),
      ∀ m : ℕ, m ≤ 12 → act (transition K k b) (weight Y Z u m) μ ≤ α * weight Y Z u m μ := by
  have bc : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨τ,ht,tiny⟩ := small_drift bc heat gate ha
  let η := min 1 (α/(1+L)^12/2)
  have ep : 0 < η := by unfold η; positivity
  have e : η ∈ Ioc (0:ℝ) 1 := ⟨ep,min_le_left _ _⟩
  have small : 2*η ≤ α/(1+L)^12 := by
    linarith [show η ≤ α/(1+L)^12/2 from min_le_right _ _]
  let D := b^(-k)
  have dp : 0 < D := Real.rpow_pos_of_pos hb.1 _
  let δ := η^8/2/D
  have hp : 0 < δ := by unfold δ; positivity
  have hw : 1+127*b ∈ Ioc (0:ℝ) 64 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨C,hc,price⟩ := moment_margin hp hw
  obtain ⟨M,hm,ratio⟩ := ratio_box ht hl (by positivity : 0 < δ/C)
  refine ⟨M,hm,fun μ out z => ?_⟩
  rcases le_total (Y μ) τ with y|y
  · exact tiny μ y
  refine drift_of_mean hb.1 heat hl ha e small μ z ?_
  have t : C * Z μ ≤ δ * Y μ := by
    have r := ratio μ out y z
    rw [div_mul_eq_mul_div] at r
    exact (le_div_iff₀' hc).mp r
  have a := (price μ).trans (add_le_add le_rfl t)
  refine (mul_le_mul_of_nonneg_left a dp.le).trans_eq ?_
  have eq : D*δ = η^8/2 := mul_div_cancel₀ _ dp.ne'
  rw [mul_add,← mul_assoc,eq]
  ring

end Unified.Local17.Physical

#check Unified.Local17.Physical.ratio_box
#print axioms Unified.Local17.Physical.ratio_box
#check Unified.Local17.Physical.bounded_drift
#print axioms Unified.Local17.Physical.bounded_drift
