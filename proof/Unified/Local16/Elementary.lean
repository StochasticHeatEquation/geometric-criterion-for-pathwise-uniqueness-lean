import Unified.Local16.CountHilbert

/-! The pointwise Hilbert integrand and its energy on a time slab. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]
  (w : ι → Test a F) (v : ι → E)

def elementary (z : Ω × Point) := ∑ i, (w i).k z • v i

theorem elementary_norm
    (h : Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0)) (z : Ω × Point) :
    ‖elementary w v z‖^2 = ∑ i, ‖v i‖^2 * (w i).k z := by
  classical
  by_cases hz : ∀ i, (w i).k z = 0
  · simp [elementary,hz]
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have he := ((w i).binary z).resolve_left hi
  have hd (j) (hji : j ≠ i) := (h hji z).resolve_right hi
  unfold elementary
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [he]
  · intro j _ hji
    simp [hd j hji]
  · intro j _ hji
    simp [hd j hji]

theorem elementary_energy
    (h : Pairwise (fun i j => ∀ z, (w i).k z = 0 ∨ (w j).k z = 0))
    (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    let U := fun p => Real.exp (-g (ω,p)) * ‖elementary w v (ω,p)‖^2
    Integrable U (intensity a) ∧
      (∫ p in before t \ before s, U p ∂intensity a) =
        ∑ i, ‖v i‖^2 * ((w i).charge g t ω - (w i).charge g s ω) := by
  intro U
  have hi (i) : Integrable (fun p => (w i).weight g (ω,p)) (intensity a) :=
    section_int ((w i).weight_simple hg hb) ω
  have he (p) : U p = ∑ i, ‖v i‖^2 * (w i).weight g (ω,p) := by
    unfold U
    rw [elementary_norm w v h,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold weight
    ring
  rw [show U = fun p => ∑ i, ‖v i‖^2 * (w i).weight g (ω,p) from funext he]
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).const_mul _),?_⟩
  rw [integral_finsetSum _ (fun i _ => ((hi i).const_mul (‖v i‖^2)).integrableOn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,setIntegral_sdiff (before_meas s) (hi i).integrableOn
    (fun _ hp => le_trans hp hst)]
  rfl

end Unified.Local16.Test
