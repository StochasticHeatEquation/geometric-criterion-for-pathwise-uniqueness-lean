import Unified.Hit27.HitWhole27

/- The supplied error may be much smaller than o(1). At a fixed grid
   this adapter uses that very error, without reselecting a subsequence.
   The product condition is confined to the reverse implication. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30 Local16
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)
open Unified.Local17.Physical (powerIndex)
open HitLimit27 (Exhausts power_limit)
universe w
set_option maxHeartbeats 1800000
variable {α γ : ℝ}

variable {u b C C₁ ε v R a x M : ℝ} {J : ℕ}
    {T : Terminal} {f : ℝ → ℝ} {L : ℝ}

theorem value_at_zero (hp : ∀ μ, IsProbabilityMeasure (T μ))
    (hm : OrdinaryMean T v) (hf : Test f L) : value T f 0 = 1 := by
  letI := hp 0
  obtain ⟨hi,he⟩ := hm 0 f L hf
  have h := (hf.loss_le_mean T 0 hi).trans he.le
  change 1 - value T f 0 ≤ ∫ y, smooth v f y ∂(0 : Measure ℝ) at h
  rw [integral_zero_measure] at h
  exact le_antisymm (hf.value_le T 0) (sub_nonpos.mp h)

theorem zero_of_supplied_short (hp : ∀ μ, IsProbabilityMeasure (T μ))
    (hm : OrdinaryMean T v) (hf : Test f L) (hs : ShortError T f v a C ε) :
    ZeroError T f v a C ε := by
  intro ν
  have h := hs 0 ν
  rw [delta,zero_add,value_at_zero hp hm hf,one_mul] at h
  exact h

theorem relative_of_zero (hd : Decreases (value T f)) (hp : ProductBound (value T f))
    (hz : ZeroError T f v a C ε) (μ ν : State) :
    0 ≤ delta T f μ ν ∧
    delta T f μ ν ≤ value T f μ * (C * v^(-a) * mass ν + ε) := by
  refine ⟨sub_nonneg.mpr (hd μ (μ+ν) ?_),?_⟩
  · rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  · unfold delta
    refine (sub_le_sub_left (hp μ ν) (value T f μ)).trans ?_
    rw [← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (hz ν) (value_nn T f μ)

theorem grid_error_relative {e m : ℕ → ℝ}
    (he : Tendsto (fun n => e n / m n) atTop (𝓝 0)) :
    Tendsto (fun n => (e n / gap) / m n) atTop (𝓝 0) := by
  apply (fixed_grid_error (e := fun n => e n / m n) he).congr'
  filter_upwards with n
  exact div_right_comm _ _ _

theorem hit_from_supplied_short {Ω : Type w} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {D : Driver P F α} {B : Fixed α}
    {X : Paths.Process Ω} {Q : ℝ≥0 → Terminal}
    (h : Actual D B γ X Q) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (r d : Fin J → ℝ≥0) (vStar : ℝ≥0) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime F σ) (heq : ∀ i, r i + d i = vStar)
    (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|)
    (hb : 0 ≤ b) (hR : 8 ≤ R) (hc : 0 ≤ C₁) (hC : 0 ≤ C)
    (hgrid : ∀ i, lag u ≤ (d i:ℝ) ∧ (d i:ℝ) ≤ 2*lag u)
    (hs : ∀ i, ShortError (Q (d i)) (test x R u b) (d i)
      (powerIndex α γ + 1/2) C ε) (M : ℝ) :
    HitTail P X r vStar hσ x R u b (powerIndex α γ) (powerIndex α γ + 1/2)
      C C₁ M (ε/gap) := by
  have hk := index_nonneg ha hg
  refine actual_hit_at h r d vStar hσ heq hu hu1 hl hk hb (by positivity)
    hR hc hC hgrid ?_ M
  intro i S
  have ht := NNReal.coe_pos.mp ((lag_pos hu).trans_le (hgrid i).1)
  exact zero_of_supplied_short (h.probability (d i)) (ordinary_mean h.realization ht)
    (test_ok hu x R b) (hs i) (S.restrict (Metric.ball x (R*√u)))

end Unified.Hit27
