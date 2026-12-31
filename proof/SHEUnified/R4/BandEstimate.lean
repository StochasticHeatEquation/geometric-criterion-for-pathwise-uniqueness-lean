import SHEUnified.R4.BrownianMesh
import SHEUnified.R4.GridBands
import SHEUnified.R4.ScaleAlarm

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Theory12
open scoped NNReal ENNReal
namespace SHEUnified.R4

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W D H K : ℝ≥0 → Ω → ℝ} {C : ℝ}

def meshWeight (D H K : ℝ≥0 → Ω → ℝ) (k n j : ℕ) (ω : Ω) :=
  bandWeight k (D (meshTime n j) ω) (H (meshTime n j) ω - K (meshTime n j) ω)

theorem meshWeight_meas (hd : Adapted F D) (hh : Adapted F H) (hk : Adapted F K)
    (k n j : ℕ) : Measurable[meshHistory F n j] (meshWeight D H K k n j) := by
  have md := hd (meshTime n j)
  have mh := hh (meshTime n j)
  have mk := hk (meshTime n j)
  let : MeasurableSpace Ω := F (meshTime n j)
  exact Measurable.ite (md measurableSet_Icc)
    (measurable_const.mul (mh.sub mk)) measurable_const

def scaleEvent (T : ℝ≥0) (D H K W : ℝ≥0 → Ω → ℝ) (k n : ℕ) :=
  sumAlarm (meshWeight D H K k n) (meshChange W n) (meshFloor n T + 1)

/-- Maximal probability summed over the first J bands. The bound has no
dependence on the number of scales or the mesh size. -/
theorem alarm_budget (hw : CellBrownian P F W) (hd : Adapted F D)
    (hh : Adapted F H) (hk : Adapted F K)
    (hc : 0 ≤ C) (hl : ∀ s ω, |H s ω - K s ω| ≤ C * |D s ω|)
    (T : ℝ≥0) (n J : ℕ) :
    ∑ k ∈ Finset.range J, P (scaleEvent T D H K W k n) ≤
      ENNReal.ofReal (2*C^2*((T:ℝ)+1)) / (1/64 : ℝ≥0∞) := by
  let L := meshFloor n T + 1
  let A (k j : ℕ) := meshWeight D H K k n j
  have hx := brownian_mesh_steps hw n
  have ma (k j) : Measurable[meshHistory F n j] (A k j) := meshWeight_meas hd hh hk k n j
  have ia (k j) : MemLp (A k j) ∞ P := by
    refine MemLp.of_bound ((ma k j).mono ((meshHistory F n).le j) le_rfl).aestronglyMeasurable C ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact weight_bound hc (hl (meshTime n j) ω) k
  have iq (k j) : Integrable (fun ω => A k j ω ^ 2) P :=
    ((ia k j).mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)).integrable_sq
  have he (j : ℕ) : ∑ k ∈ Finset.range J, (∫ ω, A k j ω ^ 2 ∂P) ≤ 2 * C^2 := by
    rw [← integral_finsetSum _ (fun k _ => iq k j)]
    have hi := integrable_finsetSum (Finset.range J) (fun k _ => iq k j)
    calc
      _ ≤ ∫ _ω, 2 * C^2 ∂P := integral_mono hi (integrable_const _)
        (fun ω => weight_budget hc (hl (meshTime n j) ω) J)
      _ = _ := by simp
  have energy : (∑ k ∈ Finset.range J, ∫ ω, leftSum (A k) (meshChange W n) L ω ^ 2 ∂P)
      ≤ 2 * C^2 * ((T:ℝ)+1) := by
    have eq (k) := leftSum_isometry hx (ma k) (ia k) L
    simp_rw [eq]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j ∈ Finset.range L, 2 * C^2 * width n := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (he j) (width_pos n).le
      _ = 2 * C^2 * ((L:ℝ) * width n) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mesh_horizon n T) (by positivity)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  rw [mul_comm,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun k _ => leftSum_maximal hx (ma k) (ia k) L)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal energy

theorem mesh_escape (hw : CellBrownian P F W) (hd : Adapted F D)
    (hh : Adapted F H) (hk : Adapted F K)
    (hc : 0 ≤ C) (hl : ∀ s ω, |H s ω - K s ω| ≤ C * |D s ω|)
    (T : ℝ≥0) (r : ℕ → ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ᶠ j in atTop, ω ∉ scaleEvent T D H K W k (r j) := by
  exact escape_scales (fun k j => scaleEvent T D H K W k (r j))
    (C := ENNReal.ofReal (2*C^2*((T:ℝ)+1)) / (1/64 : ℝ≥0∞))
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num))
    (fun j J => alarm_budget hw hd hh hk hc hl T (r j) J)

end SHEUnified.R4
