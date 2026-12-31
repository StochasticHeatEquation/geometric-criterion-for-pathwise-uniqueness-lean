import Unified.Theory14.DualArc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed

variable {D : Finset ℤ} (L : Model D)

abbrev Grid (D : Finset ℤ) := ↥D → ℝ

def outside (x : Grid D) (i : ℤ) := if h : i ∈ D then x ⟨i,h⟩ else 0

def lap (x : Grid D) (i : ↥D) : ℝ :=
  (outside x (i.val - 1) + outside x (i.val + 1) - 2 * x i) / (2 * L.l ^ 2)

def field (b : ℝ → ℝ) (x : Grid D) (i : ↥D) : ℝ :=
  lap L x i - first L * L.e i.val * b (x i)

def segment (b : ℝ → ℝ) (s t : ℝ) (x : ℝ → Grid D) : Prop :=
  ∀ r ∈ Icc s t, ∀ i, HasDerivWithinAt (fun u => x u i) (field L b (x r) i) (Icc s t) r

def power (x : ℝ) := (max x 0) ^ L.α

def cut (B : ℝ≥0) (x : ℝ) := (min (max x 0) (B : ℝ)) ^ L.α

theorem power_mono : Monotone (power L) :=
  fun _ _ h => Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl)
    (zero_le_one.trans L.hα.le)

theorem cut_mono (B : ℝ≥0) : Monotone (cut L B) :=
  fun _ _ h => Real.rpow_le_rpow (le_min (le_max_right _ _) B.coe_nonneg)
    (min_le_min (max_le_max h le_rfl) le_rfl) (zero_le_one.trans L.hα.le)

theorem cut_zero (B : ℝ≥0) : cut L B 0 = 0 := by
  simp only [cut,max_self,min_eq_left B.coe_nonneg,Real.zero_rpow (zero_lt_one.trans L.hα).ne']

theorem cut_lip (B : ℝ≥0) : ∃ C : ℝ≥0, LipschitzWith C (cut L B) := by
  have hα : 0 ≤ L.α := zero_le_one.trans L.hα.le
  let C : ℝ≥0 := ⟨L.α * (B : ℝ) ^ (L.α - 1), by positivity⟩
  have hr : LipschitzOnWith C (fun x : ℝ => x ^ L.α) (Icc 0 (B : ℝ)) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x => L.α * x ^ (L.α - 1))
    · intro x _
      exact (Real.hasDerivAt_rpow_const (Or.inr L.hα.le)).hasDerivWithinAt
    · intro x hx
      rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hα (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr L.hα.le)) hα
  have hm (x : ℝ) : min (max x 0) (B : ℝ) ∈ Icc 0 (B : ℝ) :=
    ⟨le_min (le_max_right _ _) B.coe_nonneg,min_le_right _ _⟩
  have hl : LipschitzWith 1 (fun x : ℝ => min (max x 0) (B : ℝ)) :=
    (LipschitzWith.id.max_const 0).min_const _
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => (hr.dist_le_mul _ (hm x) _ (hm y)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by simpa using hl.dist_le_mul x y) C.coe_nonneg

end Unified.Theory14.Killed
