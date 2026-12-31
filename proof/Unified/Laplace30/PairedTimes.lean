import Unified.Laplace30.CommonReceiver
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

/-- The two collections of times are combined before choosing thresholds.
The common offset of the second terminal and sample times cancels. -/
def pairedTimes (J : ℕ) (Δ ℓ : ℝ≥0) : Fin J ⊕ Fin J → ℝ≥0
  | .inl i => ((i.val + 1 : ℕ) : ℝ≥0) * Δ
  | .inr i => 2 * ℓ - (i.val:ℝ≥0) * Δ

theorem paired_pos {J : ℕ} {Δ ℓ : ℝ≥0} (hd : 0 < Δ) (hl : 0 < ℓ)
    (hj : (J:ℝ≥0)*Δ ≤ ℓ) : ∀ i, 0 < pairedTimes J Δ ℓ i := by
  rintro (i|i)
  · simp only [pairedTimes]
    positivity
  · refine tsub_pos_of_lt ?_
    have h₁ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hd.le).trans hj
    exact h₁.trans_lt (by rw [two_mul]; exact lt_add_of_pos_right _ hl)

theorem paired_inner {J j : ℕ} (hj : 0 < j) (hJ : j ≤ J) (Δ ℓ : ℝ≥0) :
    (j:ℝ≥0)*Δ ∈ range (pairedTimes J Δ ℓ) := by
  refine ⟨.inl ⟨j-1,by omega⟩,?_⟩
  simp only [pairedTimes,Nat.sub_add_cancel hj]

theorem paired_outer {J : ℕ} (i : Fin J) (Δ ℓ s u : ℝ≥0) :
    (s+u+2*ℓ) - (s+u+(i.val:ℝ≥0)*Δ) ∈ range (pairedTimes J Δ ℓ) := by
  exact ⟨.inr i,(add_tsub_add_eq_tsub_left (s+u) (2*ℓ) ((i.val:ℝ≥0)*Δ)).symm⟩

theorem paired_floor (Δ ℓ : ℝ≥0) (hΔ : 0 < Δ) :
    ((⌊(ℓ:ℝ)/(Δ:ℝ)⌋₊ : ℕ) : ℝ≥0)*Δ ≤ ℓ := by
  have ht : 0 < (Δ:ℝ) := NNReal.coe_pos.mpr hΔ
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast]
  exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))

theorem both_times {J : ℕ} {q b R C e : ℝ} {Δ ℓ : ℝ≥0} {κ : ℝ≥0 → Terminal}
    (h : rowsAt.{u} γ (pairedTimes J Δ ℓ) (fun _ => q) (fun _ => b) (fun _ => R) C e B)
    (realized : ∀ μ : State, ∃ (X : Paths.Process Ω) (v : Paths.Field Ω),
      SchemePath d B.scheme γ μ X v ∧ ∀ t, P.map (X t) = κ t μ) :
    (∀ j : ℕ, 0 < j → j ≤ J → continuousOnBall (κ ((j:ℝ≥0)*Δ))
      q b R ((j:ℝ)*(Δ:ℝ)) (massPower α γ) C e) ∧
    (∀ s u : ℝ≥0, ∀ j : Fin J,
      let t := (s+u+2*ℓ) - (s+u+(j.val:ℝ≥0)*Δ)
      continuousOnBall (κ t) q b R t (massPower α γ) C e) := by
  constructor
  · intro j hj hJ
    have ht : (((j:ℝ≥0)*Δ:ℝ≥0):ℝ) = (j:ℝ)*(Δ:ℝ) := by simp
    rw [← ht]
    exact h.receive realized (paired_inner hj hJ Δ ℓ)
  · intro s u j
    exact h.receive realized (paired_outer j Δ ℓ s u)

end Unified.Laplace30.ShortTransfer
