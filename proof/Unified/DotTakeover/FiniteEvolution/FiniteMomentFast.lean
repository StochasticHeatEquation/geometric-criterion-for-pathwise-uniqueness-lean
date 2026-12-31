import Unified.DotTakeover.FiniteEvolution.FiniteInnerFast
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
set_option maxHeartbeats 400000
noncomputable section
namespace SHEClosed.Actual.Takeover
open SheTheorem Stable Limit Driven PathSpace Tight
attribute [local irreducible] stage X deterministic finiteRead marked
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {k : ℕ} {a γ : ℝ} {δ : Index}
variable [IsProbabilityMeasure P] [F.IsComplete P]
  (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
  (b : Scheme a) (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "uₖ" => stage D L μ b hk hg

theorem stage_L2_random (T : ℕ) : MemLp (X T uₖ) 2 P := by
  obtain ⟨R,hR,hK⟩ := kernel_bounded T
  let C : ℝ := R * (k:ℝ)^γ * k
  let A := active L (T:ℝ≥0)
  let c := (intensity δ).real A.carrier
  have hv := stage_pred D L μ b hk hg
  have hrep := stage_rep D L μ b hk hg
  obtain ⟨hN,hν⟩ := boxes D L
  have hmean := (D.count_moments A).1
  let B : Ω → ℝ := fun ω => ‖deterministic T μ hk‖ + C * ((D.count A ω : ℝ) + c)
  have hB : MemLp B 2 P :=
    (memLp_const _).add ((hmean.add (memLp_const _)).const_mul C)
  refine hB.of_le (X_meas T hv hrep).aestronglyMeasurable ?_
  filter_upwards [hN,stage_inner_all D L μ b hk hg T,D.version A] with ω hN' hinner hcount
  let W := X T uₖ ω - deterministic T μ hk
  have he := hinner W
  change ⟪W,W⟫ = _ at he
  rw [real_inner_self_eq_norm_sq] at he
  have hcount' : (observed D L ω).real (region k T) = (D.count A ω : ℝ) := by
    unfold Measure.real
    change (select L (D.N ω) (region k T)).toReal = _
    rw [area,hcount]
    exact ENNReal.toReal_natCast _
  have hc' : (select L (intensity δ)).real (region k T) = c := by
    unfold Measure.real
    rw [area]
    rfl
  have hb₁ := read_bound (v:=uₖ) b hg W hN' ω R hR hK
  have hb₂ := read_bound (v:=uₖ) b hg W hν ω R hR hK
  change ‖finiteRead (observed D L ω) (marked b γ k uₖ ω) (test W)‖ ≤
    _ * (observed D L ω).real (region k T) at hb₁
  rw [hcount'] at hb₁
  rw [hc'] at hb₂
  have hbound : ‖W‖^2 ≤ ‖W‖ * (C * ((D.count A ω : ℝ)+c)) := by
    rw [he]
    have hsub : finiteRead (observed D L ω) (marked b γ k uₖ ω) (test W) -
        finiteRead (select L (intensity δ)) (marked b γ k uₖ ω) (test W) ≤
        ‖finiteRead (observed D L ω) (marked b γ k uₖ ω) (test W)‖ +
        ‖finiteRead (select L (intensity δ)) (marked b γ k uₖ ω) (test W)‖ := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith [le_abs_self (finiteRead (observed D L ω) (marked b γ k uₖ ω) (test W)),
        neg_le_abs (finiteRead (select L (intensity δ)) (marked b γ k uₖ ω) (test W))]
    refine hsub.trans ((add_le_add hb₁ hb₂).trans_eq ?_)
    dsimp only [C]
    ring
  have hC : 0 ≤ C := by unfold C; positivity
  have hcb : 0 ≤ C * ((D.count A ω : ℝ)+c) := by unfold c; positivity
  have hnorm : ‖W‖ ≤ C * ((D.count A ω : ℝ)+c) := by
    by_contra! hn
    have hpos : 0 < ‖W‖ := hcb.trans_lt hn
    nlinarith [mul_lt_mul_of_pos_left hn hpos]
  have htriangle : ‖X T uₖ ω‖ ≤ ‖W‖ + ‖deterministic T μ hk‖ := by
    simpa [W] using norm_add_le W (deterministic T μ hk)
  rw [Real.norm_of_nonneg (by dsimp only [B]; positivity)]
  dsimp only [B]
  linarith


#print axioms stage_L2_random
end SHEClosed.Actual.Takeover
