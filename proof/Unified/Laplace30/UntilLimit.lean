import Unified.Laplace30.UntilRows
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {η : ℝ}
    {X Y B G : ℝ × Ω × ℝ → ℝ} {hK : 0 < K}
    {J : ℝ → Ω → Prop}

/- The final absorption step uses the same weighted kernel bound as
L22 MarkedEnergy. Here both sides have been stopped at a common time. -/
variable {Z : ℕ → ℝ × Ω × ℝ → ℝ}

set_option maxHeartbeats 700000 in
theorem until_limit (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ha : Convex ℝ A) (hy : confined T Y) (hz : ∀ n, confined T (Z n))
    (my : Measurable Y) (mz : ∀ n, Measurable (Z n))
    (iy : MemLp Y 2 (planeNoise P)) (iz : ∀ n, MemLp (Z n) 2 (planeNoise P))
    (h₁ : ∀ n, UntilGrid D S hK μ (n+2) T J (Z n)
      (emit A ξ γ (midpoint (n+2) ∘ loc) (Z n)))
    (h₂ : UntilLine D S hK μ T J Y (emit A ξ γ loc Y)) :
    Tendsto (fun n => ∫ z, (Z n z - Y z)^2 ∂planeNoise P) atTop (𝓝 0) := by
  let B := emit A ξ γ loc Y
  let G := fun n => emit A ξ γ (midpoint (n+2) ∘ loc) (Z n)
  let M := multiplier a K S
  let δ := misfit P A ξ γ Y
  have hM := (multiplier_pos a K S).le
  have hδ (n : ℕ) : 0 ≤ δ n := misfit_nn ..
  have hq (n : ℕ) : Measurable (midpoint (n+2) ∘ loc (Ω := Ω)) :=
    (midpoint_meas _).comp loc_meas
  have hb : confined T B := emit_confined _ _ _ _ hy
  have hgg (n : ℕ) : confined T (G n) := emit_confined _ _ _ _ (hz n)
  have mb : Measurable B := emit_meas ha _ _ loc_meas my
  have mg (n : ℕ) : Measurable (G n) := emit_meas ha _ _ (hq n) (mz n)
  have ib : MemLp B 2 (planeNoise P) :=
    emit_L2 hξ hg hg' ha.ordConnected.measurableSet loc_meas iy
  have ig (n : ℕ) : MemLp (G n) 2 (planeNoise P) :=
    emit_L2 hξ hg hg' ha.ordConnected.measurableSet (hq n) (iz n)
  have hdl : Tendsto δ atTop (𝓝 0) :=
    (emit_fixed hξ hg hg' ha.ordConnected.measurableSet loc_meas
      (loc_boundary P ha) iy).comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun n => energy P 0 (Z n - Y) + δ n) atTop (𝓝 0) := by
    refine mild_stability_succ (μ := planeNoise P) (b := fun n => G n - B)
      (C := 4*M) (L := lip2 ξ γ) (E := fun n η => energy P η (Z n - Y) + δ n)
      (R := fun n _ => M * (∫ p, fixedCost P μ T B (n+2) p) + δ n)
      hT (mul_nonneg (by norm_num) hM) measurable_fst measurable_snd.snd
      (fun n => (mg n).sub mb) (fun n _ h =>
        weighted_mem ((ig n).sub ib) (confines_sub (hgg n) hb) h)
      (fun n _ _ => add_nonneg (energy_nn ..) (hδ n)) ?_ ?_ ?_ ?_
    · intro n η hη
      rw [mul_add]
      exact add_le_add (energy_lower ((iz n).sub iy) (confines_sub (hz n) hy) hη)
        (mul_le_of_le_one_left (hδ n) (weight_le hη hT.le))
    · intro η _
      simpa only [Function.comp_def,mul_zero,zero_add] using
        ((((fixedCost_limit μ hT mb ib).comp (tendsto_add_atTop_nat 2)).const_mul M).add hdl)
    · intro n η hη
      exact emit_control hξ hg hg' ha hη (hz n) hy (iz n) iy n
    · intro n η hη
      rw [add_right_comm (M * _) (δ n)]
      exact add_le_add (until_weight (Nat.succ_pos (n+1)) hT hη (hz n) hy hb (hgg n)
        mb (mg n) ib (ig n) (iz n) iy (h₁ n) h₂) le_rfl
  have h := hlim.sub hdl
  simpa only [add_sub_cancel_right,sub_zero,energy,weight,zero_mul,neg_zero,
    Real.exp_zero,one_mul,Pi.sub_apply] using h


end Unified.Laplace30.MarkedGrid
