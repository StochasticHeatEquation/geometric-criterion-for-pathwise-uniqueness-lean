import Unified.Theory05.ShiftCells

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Shift
variable {Q : Measure Ω} {H K : Field Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def avg (P Q : Measure Ω) := (2:ℝ≥0∞)⁻¹ • (P + Q)

instance avg_prob : IsProbabilityMeasure (avg P Q) := by
  constructor
  simp [avg]
  rw [← mul_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem avg_two : (2:ℝ≥0∞) • avg P Q = P + Q := by
  rw [avg,smul_smul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_smul]

abbrev space (P : Measure Ω) := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))

theorem avg_space : (2:ℝ≥0∞) • space (avg P Q) = space P + space Q := by
  unfold space
  rw [← Measure.prod_smul_right,← Measure.prod_smul_left,avg_two,Measure.add_prod,Measure.prod_add]

def Approx (P : Measure Ω) (J : ℕ → Field Ω) (H : Field Ω) :=
  Tendsto (fun n => eLpNorm (zeroExtendField (J n) - zeroExtendField H) 2 (space P)) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
theorem Approx.reduce {J : ℕ → Field Ω} {R : Measure Ω}
    (h : Approx R J H) (hp : space P ≤ (2:ℝ≥0∞) • space R) : Approx P J H := by
  let c := (2:ℝ≥0∞) ^ (1 / (2:ℝ≥0∞)).toReal
  have hc : c ≠ ∞ := by simp [c]
  have hm := ENNReal.Tendsto.const_mul (a := c) h (Or.inr hc)
  rw [mul_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => bot_le)
    (fun _ => eLpNorm_le_of_measure_le_smul hp)

def gridField (r : GridRep (avg P Q) F) : Field Ω :=
  fun q ω x => r.grid.field r.data q ω x

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem step_grid (r : GridRep (avg P Q) F) : Step P Q F (gridField r) := by
  let G := r.grid
  let a := r.data
  let J := fun i j => ((a i).cell j).field (G.left i) (G.right i) ((a i).coeff j)
  have he : gridField r = mix (fun i => mix (J i) (fun _ => 1)) (fun _ => 1) := by
    funext q ω x
    change G.field a q ω x = _
    simp only [mix,one_mul,J]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hq : q ∈ Ioc (G.left i) (G.right i)
    · have hr : (q : ℝ) ∈ Ioc (G.left i : ℝ) (G.right i : ℝ) := hq
      rw [indicator_of_mem hr]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ ((a i).cell j).carrier <;> simp [SpatialCell.field,indicator,hx,hq.1,hq.2]
    · have hr : (q : ℝ) ∉ Ioc (G.left i : ℝ) (G.right i : ℝ) := hq
      rw [indicator_of_notMem hr]
      simp [SpatialCell.field,show ¬ (G.left i < q ∧ q ≤ G.right i) from hq]
  rw [he]
  apply Step.sum
  intro i
  apply Step.sum
  intro j
  have hl := ((a i).squareIntegrable j).smul_measure (c := 2) (by norm_num)
  rw [avg_two] at hl
  exact Step.cell _ (G.ordered i) ((a i).measurable j) hl.left_of_add_measure hl.right_of_add_measure

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem zero_grid (r : GridRep (avg P Q) F) :
    zeroExtendField (gridField r) = r.grid.productField r.data := by
  funext z
  by_cases h : 0 ≤ z.1
  · simp [zeroExtendField,h,gridField,Real.coe_toNNReal _ h,ElementaryGrid.productField]
  · have hn (i) : z.1 ∉ Ioc (r.grid.left i : ℝ) (r.grid.right i : ℝ) :=
      fun hz => h ((r.grid.left i).2.trans hz.1.le)
    simp [zeroExtendField,h,ElementaryGrid.productField,ElementaryGrid.field,hn]

theorem together (p : PredictableField F H) (g : Global (avg P Q) H) :
    ∃ J : ℕ → Field Ω, (∀ n, Step P Q F (J n)) ∧ Approx P J H ∧ Approx Q J H := by
  have hx := p.mem_closure g
  change g.toLp _ ∈ closure (range (GridRep.field (P := avg P Q) (F := F))) at hx
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hx
  choose r hr using hu
  have h : Tendsto (fun n => (r n).field) atTop (𝓝 (g.toLp _)) := by simpa only [hr] using hl
  have ha : Approx (avg P Q) (fun n => gridField (r n)) H := by
    simp only [Approx,zero_grid]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (r n).grid.field_memLp (r n).data)
      _ g).mp h
  exact ⟨_,fun n => step_grid (r n),ha.reduce (by rw [avg_space]; exact le_add_of_nonneg_right (by exact bot_le)),
    ha.reduce (by rw [avg_space]; exact le_add_of_nonneg_left (by exact bot_le))⟩

end Shift
end Theory05.Walsh
