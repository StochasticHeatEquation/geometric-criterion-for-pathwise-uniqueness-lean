import Unified.Local16.AncestorOrdinary14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior

theorem h_le_one (i : ℕ) : h i ≤ 1 := by
  exact (Exterior.anti (Nat.zero_le i)).trans (by norm_num [Exterior.h])

theorem hNN_le_one (i : ℕ) : (h i).toNNReal ≤ 1 := by
  exact_mod_cast (show ((h i).toNNReal:ℝ) ≤ 1 by
    rw [Real.coe_toNNReal _ (hp i).le]; exact h_le_one i)

theorem gridRem_dyadic {N : ℕ} {t : ℝ≥0} (ht : 1 ≤ t) (i : ℕ) (hi : i < N-2) :
    gridRem N t i = (h (i+3)).toNNReal := by
  unfold gridRem Unified.AncestorWiener.clock Exterior.grid
  rw [if_pos (by omega : i+3 ≤ N)]
  exact tsub_tsub_cancel_of_le ((hNN_le_one _).trans ht)

theorem dyadic_pos (i : ℕ) : 0 < (h i).toNNReal := by
  exact Real.toNNReal_pos.mpr (hp i)

theorem r_le_one (i : ℕ) : r i ≤ 1 := by
  unfold r
  exact (Real.sqrt_le_sqrt (h_le_one i)).trans_eq Real.sqrt_one

theorem h_le_r (i : ℕ) : h i ≤ r i := by
  have hr := r_le_one i
  have hr₀ := (rp i).le
  have hsq : (r i)^2 = h i := Real.sq_sqrt (hp i).le
  nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr)]

/-- The exact terminal test required in the paper lies in the coarse
regime: η=h_N^a is positive, at most one, at most the Lebesgue length of
the tested ball, and that ball lies in [-2,2] for |y|≤1. -/
theorem terminal_test_geometry {α γ : ℝ} (A : RootAux.Admissible α γ)
    (N : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    let J := Metric.ball y (r N)
    let ζ := terminalScale (powerIndex α γ+1/2) N
    MeasurableSet J ∧ J ⊆ Set.Icc (-2:ℝ) 2 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      ζ ≤ volume.real J := by
  intro J ζ
  have ha : 1 ≤ powerIndex α γ+1/2 := by linarith [power_half_admissible A]
  have hζ : ζ ≤ h N := by
    dsimp [ζ,terminalScale]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (hp N) (h_le_one N) ha
  refine ⟨measurableSet_ball,?_,terminalScale_pos _ _,hζ.trans (h_le_one _),?_⟩
  · intro z hz
    have hz' : |z-y| < r N := by simpa [J,Real.dist_eq] using hz
    have hy' := abs_le.mp hy
    have hz'' := abs_lt.mp hz'
    have hr := r_le_one N
    exact ⟨by linarith,by linarith⟩
  · change ζ ≤ volume.real (Metric.ball y (r N))
    rw [Real.volume_real_ball (rp N).le]
    linarith [hζ,h_le_r N,(rp N).le]

/-- Finite-grid accumulation of genuinely uniform relative o_n(m).
Each ε is an upper bound on err/m, not an inference from an absolute
vanishing error. The explicit uniform o_n(1) is independent of the
starts and center. -/
theorem relative_grid_error_zero (N : ℕ) (C : ℝ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ i ∈ late N, Tendsto (fun n => ε n (i-3)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ late N, (2^(i-3):ℝ)*ε n (i-3))/C) atTop (𝓝 0) := by
  simpa using ancestor_error_zero N C ε (fun _ => 1) (by simpa using hε)

theorem relative_grid_error_le {N n : ℕ} {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (err : ℕ → ℝ) (ε : ℕ → ℕ → ℝ)
    (he : ∀ i ∈ late N, err (i-3) ≤ M*ε n (i-3)) :
    (∑ i ∈ late N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
      (∑ i ∈ late N, (2^(i-3):ℝ)*ε n (i-3))/C := by
  apply div_le_div_of_nonneg_right _ hC.le
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hM).mpr (by simpa [mul_comm] using he i hi)) (by positivity)

#print axioms gridRem_dyadic
#print axioms terminal_test_geometry
#print axioms relative_grid_error_zero
#print axioms relative_grid_error_le
end Unified.Local16.Ancestor14
