import CellScore
import CellRiemann

/-! Translation of the normalized Brownian readings from the actual white record.
No pathwise continuity is required of the raw countable-time readings. -/
noncomputable section
open Set MeasureTheory Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified.Theory11 SHEClosed.Actual.Tight
namespace DotCM.Cells
variable {S : Finset ℤ} (M : Model S) (i : S) (a b : ℝ≥0) (r : ℝ)

def scale (j : S) := r * volume.real (zone M j ∩ zone M i) /
  Real.sqrt (volume.real (cell M i a b).carrier) / Real.sqrt M.l

def speed (j : S) (t : ℝ≥0) :=
  (Ioc (a:ℝ) (b:ℝ)).indicator (fun _ => scale M i a b r j) t

theorem speed_meas (j : S) : Measurable (speed M i a b r j) :=
  (measurable_const.indicator measurableSet_Ioc).comp NNReal.continuous_coe.measurable

theorem speed_nonneg (hr : 0 ≤ r) (j : S) (t : ℝ≥0) : 0 ≤ speed M i a b r j t := by
  apply indicator_nonneg
  intro x hx
  unfold scale
  exact div_nonneg (div_nonneg (mul_nonneg hr measureReal_nonneg) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

theorem speed_bound (j : S) : ∃ K, ∀ t, ‖speed M i a b r j t‖ ≤ K := by
  refine ⟨‖scale M i a b r j‖,fun t => ?_⟩
  by_cases ht : (t:ℝ) ∈ Ioc (a:ℝ) (b:ℝ) <;> simp [speed,ht]

theorem speed_integral (j : S) (t : ℝ≥0) :
    primitive (fun s => speed M i a b r j s.toNNReal) t =
      ⟪ind (cell M j 0 t),r • unitCell (cell M i a b)⟫ / Real.sqrt M.l := by
  have he : (cell M j 0 t).carrier ∩ (cell M i a b).carrier =
      (Ioc (0:ℝ) (t:ℝ) ∩ Ioc (a:ℝ) (b:ℝ)) ×ˢ (zone M j ∩ zone M i) := by
    ext z
    simp only [cell,NNReal.coe_zero,mem_inter_iff,mem_prod]
    tauto
  have eq : primitive (fun s => speed M i a b r j s.toNNReal) t =
      ∫ s in Ioc (0:ℝ) (t:ℝ), (Ioc (a:ℝ) (b:ℝ)).indicator
        (fun _ => scale M i a b r j) s := by
    rw [primitive,intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only [speed]
    rw [Real.coe_toNNReal x hx.1.le]
  rw [eq,setIntegral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
    real_inner_smul_right,cell_overlap,he,scale]
  simp only [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
  ring

end DotCM.Cells

#print axioms DotCM.Cells.speed_integral
