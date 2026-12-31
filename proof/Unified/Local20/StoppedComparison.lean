import Unified.Local20.RestartMean
import Unified.Local20.Signed
import Unified.Local20.CutTail
import Unified.Local20.Geometry

/-! From actual same-noise weak solutions to conditional comparison
on the shifted unit interval. V is a given linear field driven by
the very same shifted noise, with signed initial state Xτ - Yτ. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {A B : Ω → Field}

theorem finite_sub_pred (p : Tail.Pred F (readField A)) (q : Tail.Pred F (readField B))
    (ha : FiniteWeighted P 2 A) (hb : FiniteWeighted P 2 B) :
    FiniteWeighted P 2 (A-B) := by
  have hh : ∀ᵐ ω ∂P, eLpNorm' (weight • (A-B) ω) 2 slab ≤
      eLpNorm' (weight • A ω) 2 slab + eLpNorm' (weight • B ω) 2 slab := by
    filter_upwards [ha.meas,hb.meas] with ω h g
    have hle := eLpNorm'_add_le (μ := slab) (measurable_weight.smul h).aestronglyMeasurable
      (measurable_weight.smul g).neg.aestronglyMeasurable (by norm_num : (1:ℝ) ≤ 2)
    rw [eLpNorm'_neg] at hle
    have eq : weight • (A - B) ω = weight • A ω + -(weight • B ω) := by
      funext z
      exact (mul_sub (weight z) (A ω z) (B ω z)).trans (sub_eq_add_neg _ _)
    rw [eq]
    exact hle
  refine ⟨(ha.meas.and hb.meas).mono fun _ h => h.1.sub h.2,?_,?_⟩
  · filter_upwards [ha.finite,hb.finite,hh] with ω hi hj he
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hi,hj⟩) he
  · refine (ha.integrable.add hb.integrable).mono'
      (weighted_norm_meas (pred_sub p q)).aestronglyMeasurable ?_
    filter_upwards [ha.finite,hb.finite,hh] with ω hi hj he
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi,hj⟩) he
    rw [ENNReal.toReal_add hi hj] at h
    rw [Real.norm_of_nonneg (show 0 ≤ normAt 2 (A-B) ω from wNorm_nonneg _ _)]
    exact h

def delta (τ : Ω → ℝ≥0) (u v : Paths.Field Ω) :=
  lifted (Shift.density τ u) - lifted (Shift.density τ v)

def stoppedResidual (τ : Ω → ℝ≥0) (γ : ℝ) (b : Ω → Field) (u v : Paths.Field Ω) :=
  remainder b (lifted (Shift.density τ u)) (lifted (Shift.density τ v))
    (amplitude γ (Shift.density τ u)) (amplitude γ (Shift.density τ v))

def signedStart (τ : Ω → ℝ≥0) (X Y : Paths.Process Ω) :=
  start (Shift.state τ X) - start (Shift.state τ Y)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {b V : Ω → Field} {N : ℝ≥0 → Ω → Hilbert} {γ : ℝ} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

set_option maxHeartbeats 600000 in
theorem white_stopped_comparison
    (hX : Gaussian.Solution W γ μ X u) (hY : Gaussian.Solution W γ ν Y v) (hγ : 0 ≤ γ)
    (hi : Integrable (fun ω => ((X (τ ω) ω).mass : ℝ)) P)
    (hj : Integrable (fun ω => ((Y (τ ω) ω).mass : ℝ)) P)
    (hc : MeanPower P 2 γ (Shift.density τ u)) (hd : MeanPower P 2 γ (Shift.density τ v))
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred (Shift.filtration hτ) (readField b))
    (pv : Tail.Pred (Shift.filtration hτ) (readField V))
    (iv : FiniteWeighted P 2 V) (hr : FiniteWeighted P 2 (stoppedResidual τ γ b u v))
    (hv : Mild P (signedStart τ X Y) N V)
    (j : Tail.Walsh (Shift.randomWhite W hτ) e (driver_pred (linear_pred pb pv))
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) N)
    (hG : G ≤ hτ.measurableSpace) :
    Integrable (weightedNorm (delta τ u v) V) P ∧
    ∀ᵐ ω ∂P, P[weightedNorm (delta τ u v) V | G] ω ≤ errorCost (Tail.gaussConst 1) *
      P[fun w => residualClock 2 (stoppedResidual τ γ b u v) w ^ ((1:ℝ)/2) | G] ω := by
  have pu := Shift.field hτ hX.paths.predictable
  have pw := Shift.field hτ hY.paths.predictable
  have p := pred_sub (lifted_pred pu) (lifted_pred pw)
  have iu := finite_sub_pred (lifted_pred pu) (lifted_pred pw)
    (white_restart_mean e hτ hX hγ hi hc) (white_restart_mean e hτ hY hγ hj hd)
  obtain ⟨_,_,jx,hx⟩ := white_restart e hτ hX
  obtain ⟨_,_,jy,hy⟩ := white_restart e hτ hY
  obtain ⟨_,r,k,hu⟩ := walsh_signed (threshold_pos _ _).le hb hx hy iu hr
    (amplitude_pred pu γ) (amplitude_pred pw γ) jx jy
  have hG' : G ≤ Shift.filtration hτ 0 := by rwa [Shift.zero]
  exact conditional_clock (by norm_num) (finite_sub_pred p pv iu iv) hr
    (walsh_comparison hG' hb hu hv iu iv hr r (linear_pred pb pv) k j)

set_option maxHeartbeats 600000 in
theorem jump_stopped_comparison
    (hX : Stable.LocalSolution D γ μ X u) (hY : Stable.LocalSolution D γ ν Y v) (hγ : 0 ≤ γ)
    (hi : Integrable (fun ω => ((X (τ ω) ω).mass : ℝ)) P)
    (hj : Integrable (fun ω => ((Y (τ ω) ω).mass : ℝ)) P)
    (hc : MeanPower P α.val γ (Shift.density τ u)) (hd : MeanPower P α.val γ (Shift.density τ v))
    (hb : Coefficient P (threshold α.val (stableCost α)) b)
    (pb : Tail.Pred (Shift.filtration hτ) (readField b))
    (pv : Tail.Pred (Shift.filtration hτ) (readField V))
    (iv : FiniteWeighted P 2 V) (hr : FiniteWeighted P α.val (stoppedResidual τ γ b u v))
    (hv : Mild P (signedStart τ X Y) N V)
    (j : Tail.Jump e (Shift.randomPRM D hτ) (driver (linearInput b V)) 0 1 univ N)
    (hG : G ≤ hτ.measurableSpace) :
    Integrable (weightedNorm (delta τ u v) V) P ∧
    ∀ᵐ ω ∂P, P[weightedNorm (delta τ u v) V | G] ω ≤ errorCost (stableCost α) *
      P[fun w => residualClock α.val (stoppedResidual τ γ b u v) w ^ (1/α.val) | G] ω := by
  have pu := Shift.field hτ hX.paths.predictable
  have pw := Shift.field hτ hY.paths.predictable
  have p := pred_sub (lifted_pred pu) (lifted_pred pw)
  have iu := finite_sub_pred (lifted_pred pu) (lifted_pred pw)
    (jump_restart_mean e hτ hX hγ hi hc) (jump_restart_mean e hτ hY hγ hj hd)
  obtain ⟨_,jx,hx,fx⟩ := jump_restart e hτ hX
  obtain ⟨_,jy,hy,fy⟩ := jump_restart e hτ hY
  obtain ⟨_,k,hu⟩ := jump_signed (threshold_pos _ _).le hb hx hy iu hr
    (amplitude_pred pu γ) (amplitude_pred pw γ) fx fy jx jy
  have hG' : G ≤ Shift.filtration hτ 0 := by rwa [Shift.zero]
  have pr := pred_sub (amplitude_pred pu γ) (amplitude_pred pw γ)
  have r : Tail.Pred (Shift.filtration hτ) (readField
      (forcing b (delta τ u v) (stoppedResidual τ γ b u v))) := by
    rw [delta,stoppedResidual,residual_eq]
    exact pr
  exact conditional_clock (zero_lt_one.trans α.property.1) (finite_sub_pred p pv iu iv) hr
    (jump_comparison hG' hb hu hv iu iv hr r (linear_pred pb pv) k j)

end Unified.Local20

#check Unified.Local20.white_stopped_comparison
#check Unified.Local20.jump_stopped_comparison
#print axioms Unified.Local20.white_stopped_comparison
#print axioms Unified.Local20.jump_stopped_comparison
