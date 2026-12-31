import Unified.Theory10.Tail

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

/-- No change of the approximating sequence is needed on conditioning, even
on a sigma-finite auxiliary space such as the retained intensity space. -/
theorem common_approximation (B : Window a) {X H : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] [NormedAddCommGroup H]
    (f : Ω × X → H) (u : ℕ → Ω × X → H) (hf : MemLp f 2 (P.prod ν))
    (ht : Tendsto (fun n => eLpNorm (u n - f) 2 (P.prod ν)) atTop (𝓝 0)) :
    let Q := P[|absent D B]
    MemLp f 2 (Q.prod ν) ∧
    Tendsto (fun n => eLpNorm (u n - f) 2 (Q.prod ν)) atTop (𝓝 0) := by
  intro Q
  let c := (P (absent D B))⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr (absent_pos D B).ne'
  have h : Q.prod ν ≤ c • P.prod ν := by
    unfold Q ProbabilityTheory.cond
    rw [Measure.prod_smul_left]
    have hprod : (P.restrict (absent D B)).prod ν ≤ P.prod ν :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    intro S
    simp only [smul_apply,smul_eq_mul,c]
    exact mul_le_mul_of_nonneg_left (hprod S) (by positivity)
  refine ⟨hf.of_measure_le_smul hc h,?_⟩
  have hk : c ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr hk)
  rw [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le) (fun _ => eLpNorm_le_of_measure_le_smul h)

/-- The closed original integral transfers along predictable finite block
approximations. The retained and drift limits here only require convergence
in conditional probability. -/
theorem integral_transfer (B : Window a) (b : ℕ → ℕ → Block a F)
    (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)
    {f : (elementary a P F).topologicalClosure}
    (hf : Tendsto (fun n => ∑ i ∈ s n, c n i • (b n i).inClosure P) atTop (𝓝 f))
    {Y Z : Ω → ℝ}
    (hy : TendstoInMeasure (P[|absent D B])
      (fun n ω => ∑ i ∈ s n, c n i * (keep B (b n i)).increment D ω) atTop Y)
    (hz : TendstoInMeasure (P[|absent D B])
      (fun n ω => ∑ i ∈ s n, c n i * drift B (b n i) ω) atTop Z) :
    ⇑(D.integralL2 f) =ᵐ[P[|absent D B]] Y - Z := by
  have hi := (D.integralL2.continuous.tendsto f).comp hf
  exact transfer_limits cond_absolutelyContinuous (tendstoInMeasure_of_tendsto_Lp hi)
    hy hz (fun n => simple_transfer D B (s n) (c n) (b n))

end Unified.Theory10
#print axioms Unified.Theory10.common_approximation
#print axioms Unified.Theory10.integral_transfer
