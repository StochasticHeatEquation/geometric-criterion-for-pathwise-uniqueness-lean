import Unified.Theory12.CellTest
import Unified.Theory12.ImpulseCost

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

abbrev Scatter (Ω : Type*) [MeasurableSpace Ω] :=
  ((MeasurableEquiv.prodAssoc : ((ℝ × ℝ) × Ω) ≃ᵐ ℝ × ℝ × Ω).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm))

theorem scatter_preserves (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (Scatter Ω) (volume.prod P) (planeNoise P) := by
  have hs : MeasurePreserving Prod.swap ((volume : Measure ℝ).prod P) (P.prod volume) :=
    Measure.measurePreserving_swap
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hs).comp
    (measurePreserving_prodAssoc volume volume P)

def row (f : ℝ × Ω × ℝ → ℝ) (p : ℝ × ℝ) (ω : Ω) := f (p.1,ω,p.2)

def energy (P : Measure Ω) (η : ℝ) (f : ℝ × Ω × ℝ → ℝ) :=
  ∫ z, weight η z.1 * f z ^ 2 ∂planeNoise P

variable {f : ℝ × Ω × ℝ → ℝ} {T η : ℝ}

theorem row_to_L2 (hm : Measurable f) {D : ℝ × ℝ → ℝ} (hd : Integrable D)
    (h : ∀ᵐ p ∂volume, MemLp (row f p) 2 P ∧ (∫ ω, row f p ω ^ 2 ∂P) ≤ D p) :
    MemLp f 2 (planeNoise P) := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  apply ((scatter_preserves P).integrable_comp_emb (Scatter Ω).measurableEmbedding).mp
  have he := ((hm.comp (Scatter Ω).measurable).pow_const (2:ℕ)).stronglyMeasurable
  apply (integrable_prod_iff he.aestronglyMeasurable).mpr
  refine ⟨h.mono fun _ hp => hp.1.integrable_sq, ?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine hd.mono' he.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [h] with p hp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hp.2

theorem energy_rows (hi : Integrable (fun z => weight η z.1 * f z ^ 2) (planeNoise P)) :
    Integrable (fun p : ℝ × ℝ => weight η p.1 * ∫ ω, row f p ω ^ 2 ∂P) ∧
    energy P η f = ∫ p : ℝ × ℝ, weight η p.1 * ∫ ω, row f p ω ^ 2 ∂P := by
  have ht : Integrable (fun z : (ℝ × ℝ) × Ω => weight η z.1.1 * row f z.1 z.2 ^ 2)
      (volume.prod P) := (scatter_preserves P).integrable_comp_of_integrable hi
  have he := ht.integral_prod_left
  simp only [integral_const_mul] at he
  refine ⟨he,?_⟩
  unfold energy
  rw [← (scatter_preserves P).integral_comp']
  exact (integral_prod _ ht).trans (by simp only [integral_const_mul])

def confined (T : ℝ) (f : ℝ × Ω × ℝ → ℝ) :=
  ∀ z, z.1 ∉ Set.Ioo 0 T → f z = 0

omit [IsProbabilityMeasure P] in
theorem weighted_mem (hi : MemLp f 2 (planeNoise P)) (hs : confined T f) (hη : 0 ≤ η) :
    Integrable (fun z => weight η z.1 * f z ^ 2) (planeNoise P) := by
  have hw : Measurable (fun z : ℝ × Ω × ℝ => weight η z.1) := by unfold weight; fun_prop
  refine hi.integrable_sq.mono' (hw.aestronglyMeasurable.mul hi.integrable_sq.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _ _).le (sq_nonneg _))]
  by_cases h : z.1 ∈ Set.Ioo 0 T
  · exact mul_le_of_le_one_left (sq_nonneg _) (weight_le hη h.1.le)
  · simp [hs z h]

theorem energy_nn (P : Measure Ω) (η : ℝ) (f : ℝ × Ω × ℝ → ℝ) : 0 ≤ energy P η f :=
  integral_nonneg fun _ => mul_nonneg (weight_pos _ _).le (sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem energy_lower (hi : MemLp f 2 (planeNoise P)) (hs : confined T f) (hη : 0 ≤ η) :
    weight η T * energy P 0 f ≤ energy P η f := by
  unfold energy
  rw [← integral_const_mul]
  refine integral_mono ((weighted_mem hi hs le_rfl).const_mul _) (weighted_mem hi hs hη) ?_
  intro z
  by_cases h : z.1 ∈ Set.Ioo 0 T
  · have hw : weight η T ≤ weight η z.1 :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h.2.le hη))
    simpa [weight] using mul_le_mul_of_nonneg_right hw (sq_nonneg (f z))
  · simp [hs z h]

theorem reads_second {W : WhiteNoise P F} {X : Ω → ℝ} (h : Reads W X f) :
    MemLp X 2 P ∧ (∫ ω, X ω ^ 2 ∂P) = ∫ z, f z ^ 2 ∂planeNoise P := by
  obtain ⟨a,hx,hf⟩ := h
  refine ⟨(Lp.memLp _).ae_eq hx.symm,?_⟩
  calc
    _ = ‖closureIntegral W a‖^2 := by
      rw [lp_square]
      exact integral_congr_ae (hx.mono fun _ he => congrArg (fun x : ℝ => x^2) he)
    _ = ‖a.val‖^2 := by rw [(closureIntegral W).norm_map]; rfl
    _ = _ := by
      rw [lp_square]
      exact integral_congr_ae (hf.symm.mono fun _ he => congrArg (fun x : ℝ => x^2) he)

theorem reads_sub {W : WhiteNoise P F} {X Y : Ω → ℝ} {g : ℝ × Ω × ℝ → ℝ}
    (hx : Reads W X f) (hy : Reads W Y g) :
    Reads W (fun ω => X ω - Y ω) (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using reads_add hx (reads_scale (-1) hy)

end Unified.Theory12
