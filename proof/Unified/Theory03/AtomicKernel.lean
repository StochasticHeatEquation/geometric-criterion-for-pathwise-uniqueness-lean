import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter SheTheorem
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {η : FiniteMeasure ℝ}
    {b d k γ c C : ℝ}

/-- The exact pairing η(P_b 1_A) in the short-interval survival bound. -/
def gapPair (η : FiniteMeasure ℝ) (b : ℝ) (A : Set ℝ) : ℝ :=
  ∫ z, (∫ y in A, heatKernel b (z-y)) ∂η.toMeasure

theorem atom_eval (hη : η.toMeasure = ∑ i, Measure.dirac (x i)) (f : ℝ → ℝ) :
    ∫ y, f y ∂η.toMeasure = ∑ i, f (x i) := by
  rw [hη, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem atom_self (hη : η.toMeasure = ∑ i, Measure.dirac (x i)) (b : ℝ) (i : ι) :
    heatKernel b 0 ≤ HeatStart.evolve η b (x i) := by
  rw [HeatStart.evolve, atom_eval hη]
  simpa only [sub_self] using
    (Finset.single_le_sum (f := fun j => heatKernel b (x i - x j))
      (fun _ _ => heatKernel_nonneg _ _) (Finset.mem_univ i))

/-- The loss from replacing b by 2b is constant. The remaining Gaussian
factor is estimated using the distance from the enlarged window. -/
theorem gap_kernel {u : ℝ} (hb : 0 < b) (hd : 0 < d) (hu : d ≤ |u|) :
    heatKernel b u ≤ (Real.sqrt 2 * Real.exp (-(d^2/4)*b⁻¹)) * heatKernel (2*b) u := by
  have he : -(u^2)/(2*b) ≤ -(d^2/4)*b⁻¹ + -(u^2)/(2*(2*b)) := by
    have h : d^2 ≤ u^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hd.le hu 2
    field_simp
    linarith
  have hs : Real.sqrt (2*Real.pi*(2*b)) = Real.sqrt 2 * Real.sqrt (2*Real.pi*b) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [heatKernel, ite_eq_left hb, heatKernel, ite_eq_left (by positivity : 0 < 2*b), hs]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity :
    0 ≤ (Real.sqrt (2*Real.pi*b))⁻¹)).trans_eq
  rw [Real.exp_add]
  field_simp

theorem gap_pair_bound (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hb : 0 < b) (hd : 0 < d) {A : Set ℝ} (ha : ∀ y ∈ A, ∀ i, d ≤ |x i-y|) :
    0 ≤ gapPair η b A ∧ gapPair η b A ≤
      (Fintype.card ι : ℝ) * (Real.sqrt 2 * Real.exp (-(d^2/4)*b⁻¹)) := by
  constructor
  · exact integral_nonneg fun _ => integral_nonneg fun _ => heatKernel_nonneg _ _
  rw [gapPair, atom_eval hη]
  let M := Real.sqrt 2 * Real.exp (-(d^2/4)*b⁻¹)
  have hm : 0 ≤ M := by unfold M; positivity
  have h2 : 0 < 2*b := by positivity
  have h (i : ι) : (∫ y in A, heatKernel b (x i-y)) ≤ M := by
    have hi := (integrable_heatKernel_sub h2 (x i)).const_mul M
    calc
      _ ≤ ∫ y in A, M * heatKernel (2*b) (x i-y) := by
        apply integral_mono_ae (integrable_heatKernel_sub hb (x i)).integrableOn hi.integrableOn
        have hs : A ⊆ {y | d ≤ |x i-y|} := fun y hy => ha y hy i
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
          (ae_restrict_mem (isClosed_le continuous_const
            (continuous_const.sub continuous_id).abs).measurableSet)] with y hy
        exact gap_kernel hb hd hy
      _ ≤ ∫ y, M * heatKernel (2*b) (x i-y) :=
        integral_mono_measure Measure.restrict_le_self
          (ae_of_all _ fun _ => mul_nonneg hm (heatKernel_nonneg _ _)) hi
      _ = M := by rw [integral_const_mul, integral_heatKernel_sub h2, mul_one]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

#check gapPair
#print axioms gapPair
#check atom_eval
#print axioms atom_eval
#check atom_self
#print axioms atom_self
#check gap_kernel
#print axioms gap_kernel
#check gap_pair_bound
#print axioms gap_pair_bound
end Unified.Theory03.Forward
