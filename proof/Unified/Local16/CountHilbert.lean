import Unified.Local16.CountCross
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Conditional isometry for finite Hilbert-valued elementary integrals.
The vectors need not be orthogonal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

theorem count_hilbert (w : ι → Test a F) (v : ι → E)
    (h : Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0))
    {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    let Q := c.law D hl hu hb T
    let L := fun i => (w i).noise D (c.kernel l u)
    let A := fun i => (w i).charge (c.kernel l u)
    let J := fun ω => ∑ i, (L i t ω - L i s ω) • v i
    IntegrableOn (fun ω => ‖J ω‖^2) B Q ∧
      (∫ ω in B, ‖J ω‖^2 ∂Q) =
        ∑ i, ‖v i‖^2 * ∫ ω in B, A i t ω - A i s ω ∂Q := by
  classical
  intro Q L A J
  let X := fun i ω => L i t ω - L i s ω
  let Z := fun i j ω => inner ℝ (v i) (v j) * (X i ω * X j ω)
  have hd (i) : IntegrableOn (fun ω => (X i ω)^2) B Q ∧
      (∫ ω in B, (X i ω)^2 ∂Q) = ∫ ω in B, A i t ω - A i s ω ∂Q :=
    c.count_second D hl hu hb (w i) hst ht hB
  have hc (i j) (hij : i ≠ j) : IntegrableOn (fun ω => X i ω * X j ω) B Q ∧
      (∫ ω in B, X i ω * X j ω ∂Q) = 0 :=
    c.count_cross D hl hu hb (w i) (w j) (h hij) hst ht hB
  have hi (i j) : IntegrableOn (Z i j) B Q := by
    by_cases hij : i = j
    · subst j
      simpa only [Z,sq,IntegrableOn] using (hd i).1.const_mul (inner ℝ (v i) (v i))
    · exact (hc i j hij).1.const_mul _
  have he (ω) : ‖J ω‖^2 = ∑ i, ∑ j, Z i j ω := by
    rw [← real_inner_self_eq_norm_sq]
    unfold J
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right]
    unfold Z X
    ring
  simp_rw [he]
  have hj (i) : IntegrableOn (fun ω => ∑ j, Z i j ω) B Q :=
    integrable_finsetSum _ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · unfold Z
    simp_rw [← sq]
    rw [integral_const_mul,real_inner_self_eq_norm_sq,(hd i).2]
  · intro j _ hji
    unfold Z
    rw [integral_const_mul,(hc i j hji.symm).2,mul_zero]

end Unified.Local16.Control
