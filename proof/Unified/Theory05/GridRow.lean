import Unified.Theory05.GridDelta

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

-- Orthogonality and the surplus inequality adapted from
-- Theory13.Orthogonal and Theory13.RowLimit (1505ddb80).
theorem pythagoras {n : ℕ} {U : ℕ → Ω → ℝ}
    (hu : ∀ i < n, MemLp (U i) 2 P)
    (ho : ∀ i < n, ∀ j < n, i < j → (∫ ω, U i ω * U j ω ∂P) = 0) :
    (∫ ω, (∑ i ∈ Finset.range n, U i ω)^2 ∂P) =
      ∫ ω, ∑ i ∈ Finset.range n, (U i ω)^2 ∂P := by
  have hi i (hai : i ∈ Finset.range n) j (haj : j ∈ Finset.range n) :
      Integrable (fun ω => U i ω * U j ω) P :=
    (hu i (Finset.mem_range.mp hai)).integrable_mul (hu j (Finset.mem_range.mp haj))
  simp_rw [sq,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i hai => ?_),integral_finsetSum _ (fun i hai => hi i hai i hai)]
  · refine Finset.sum_congr rfl fun i hai => ?_
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (hi i hai),Finset.sum_eq_single_of_mem i hai]
    intro j haj hne
    rcases lt_or_gt_of_ne hne with hj|hj
    · simp_rw [mul_comm (U i _)]
      exact ho _ (Finset.mem_range.mp haj) _ (Finset.mem_range.mp hai) hj
    · exact ho _ (Finset.mem_range.mp hai) _ (Finset.mem_range.mp haj) hj
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (hi i hai)

def surplus (n : ℕ) (u : ℕ → ℝ) :=
  max 0 ((∑ i ∈ Finset.range n, (u i)^2) - (∑ i ∈ Finset.range n, u i)^2 / 2)

theorem surplus_bound {n : ℕ} {u a : ℕ → ℝ} {δ C : ℝ} (hd : 0 ≤ δ) (hC : 0 ≤ C)
    (ha : (∑ i ∈ Finset.range n, a i) ≤ C)
    (hu : ∀ i < n, |u i| ≤ u i + 2 * a i ∧ u i + 2 * a i ≤ δ) :
    surplus n u ≤ δ^2 / 2 + 2 * δ * C := by
  have he : (∑ i ∈ Finset.range n, (u i)^2) ≤
      δ * ∑ i ∈ Finset.range n, (u i + 2 * a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1,h2⟩ := hu i (Finset.mem_range.mp hi)
    rw [← sq_abs,sq]
    exact mul_le_mul (h1.trans h2) h1 (abs_nonneg _) hd
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at he
  refine max_le (by positivity) ?_
  nlinarith [sq_nonneg ((∑ i ∈ Finset.range n, u i) - δ)]


variable [IsProbabilityMeasure P] {C : ℝ}
def row (X q : ℝ≥0 → Ω → ℝ) (p : ℕ → ℝ≥0) (ω : Ω) (i : ℕ) :=
  err X q (p i) (p (i+1)) ω

theorem control (h : Bounded X q F P C) {p : ℕ → ℝ≥0} (hp : Monotone p) (n : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range n, row X q p ω i)^2) P ∧
    (∫ ω, (∑ i ∈ Finset.range n, row X q p ω i)^2 ∂P) ≤
      2 * ∫ ω, surplus n (row X q p ω) ∂P := by
  have hm (i) := err_meas h (hp (Nat.le_succ i))
  have hi i (_ : i ∈ Finset.range n) : MemLp (fun ω => row X q p ω i) 2 P := by
    exact MemLp.of_bound (((hm i).mono (F.le _) le_rfl).aestronglyMeasurable) _
      (by simpa only [Real.norm_eq_abs] using! err_bound h (p i) (p (i+1)))
  have hs := memLp_finsetSum (Finset.range n) hi
  have hsum := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs
  have he : (∫ ω, (∑ i ∈ Finset.range n, row X q p ω i)^2 ∂P) =
      ∫ ω, ∑ i ∈ Finset.range n, (row X q p ω i)^2 ∂P := by
    refine pythagoras (fun i hi' => hi i (Finset.mem_range.mpr hi')) ?_
    intro i _ j _ hij
    have hx := residual_center h (hp (Nat.le_succ j))
      ((hm i).mono (F.mono (hp hij)) le_rfl) (err_bound h _ _)
    simpa only [setIntegral_univ] using! hx.2 univ MeasurableSet.univ
  have hd : Integrable (fun ω => ∑ i ∈ Finset.range n, (row X q p ω i)^2) P :=
    integrable_finsetSum _ (fun i hx =>
      (memLp_two_iff_integrable_sq (hi i hx).aestronglyMeasurable).mp (hi i hx))
  have hd' := hd.sub (hsum.div_const 2)
  have hu : Integrable (fun ω => surplus n (row X q p ω)) P :=
    (integrable_const 0).sup hd'
  have hh := integral_mono hd' hu (fun ω => le_max_right ..)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hd (hsum.div_const 2),integral_div,he] at hh
  exact ⟨hsum,by linarith⟩

#print axioms control
end Theory05.Walsh.Grid
