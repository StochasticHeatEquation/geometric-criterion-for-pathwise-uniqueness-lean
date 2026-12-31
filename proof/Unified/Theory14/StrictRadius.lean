import Unified.Theory14.StrictFatou
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-! The endpoint cancellation for the outer-cover argument. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace Unified.Theory14.StrictVisits

variable {Ω : Type*} {Γ : Ω → Set ℝ}
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {I : (n : ℕ) → ι n → Set ℝ}

variable {b r C D : ℝ}

omit [∀ n, Fintype (ι n)] in
/-- Any placement of the original windows works for the mesh estimate. -/
theorem window_mesh (hb : b ∈ Ioo (0 : ℝ) 1) (x : (n : ℕ) → ι n → ℝ) :
    Tendsto (fun n => mesh (fun j => Ioo (x n j - Real.sqrt (b ^ n))
      (x n j + Real.sqrt (b ^ n)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.sqrt (b ^ n))) atTop (𝓝 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2
    simpa [Function.comp_def] using ((ENNReal.continuous_ofReal.tendsto _).comp (he.sqrt.const_mul 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) _
  intro n
  refine iSup_le fun j => Metric.ediam_le_of_forall_dist_le ?_
  rintro u ⟨hu,hU⟩ v ⟨hv,hV⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

theorem critical_factor (hb : 0 < b) (n : ℕ) :
    b ^ (-(n : ℝ) / 2) * (Real.sqrt b) ^ n = 1 := by
  have h : (Real.sqrt b) ^ n ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr hb).ne'
  rw [neg_div,Real.rpow_neg hb.le,show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring,
    Real.rpow_mul_natCast hb.le,← Real.sqrt_eq_rpow,inv_mul_cancel₀ h]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {H : Set Ω}

/-- Separate the deterministic cardinality estimate from the
unconditional, single-cell hit estimates. -/
theorem expectation_bound (hm : ∀ n j, MeasurableSet (cellHit Γ (I n j)))
    (hr : 0 ≤ r) (hd : 0 ≤ D)
    (size : ∀ n, (Fintype.card (ι n) : ℝ) ≤ C * b ^ (-(n : ℝ) / 2))
    (one : ∀ n j, P.real (cellHit Γ (I n j)) ≤ D * r ^ n) (n : ℕ) :
    (∫ ω, (hitCount Γ (I n) ω : ℝ) ∂P) ≤ (C * D) * b ^ (-(n : ℝ) / 2) * r ^ n := by
  rw [expectation_eq (hm n)]
  calc
    _ ≤ ∑ _ : ι n, D * r ^ n := Finset.sum_le_sum fun j _ => one n j
    _ = (Fintype.card (ι n) : ℝ) * (D * r ^ n) := by simp
    _ ≤ C * b ^ (-(n : ℝ) / 2) * (D * r ^ n) :=
      mul_le_mul_of_nonneg_right (size n) (mul_nonneg hd (pow_nonneg hr n))
    _ = _ := by ring

theorem strict_radius (hb : b ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (covers : ∀ n, Icc (-2) 2 ⊆ ⋃ j, I n j)
    (shrinks : Tendsto (fun n => mesh (I n)) atTop (𝓝 0))
    (hm : ∀ n j, MeasurableSet (cellHit Γ (I n j)))
    (hp : 0 < P H)
    (hi : ∀ᵐ ω ∂P, ω ∈ H → (Γ ω ∩ Ioo (-2) 2).Infinite)
    (bound : ∀ n, (∫ ω, (hitCount Γ (I n) ω : ℝ) ∂P) ≤
      C * b ^ (-(n : ℝ) / 2) * r ^ n) : Real.sqrt b < r := by
  refine lt_of_le_of_ne hr.1 fun he => ?_
  refine fatou_cover_contradiction covers shrinks hm hp hi (K := C) fun n => ?_
  exact (bound n).trans_eq (by rw [← he,mul_assoc,critical_factor hb.1,mul_one])

end Unified.Theory14.StrictVisits
