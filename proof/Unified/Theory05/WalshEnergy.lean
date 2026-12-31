import Unified.Theory05.WalshLinear

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

def slab (t : ℝ≥0) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0:ℝ) t)).prod volume

def readAt (K : Field Ω) (ω : Ω) (z : ℝ × ℝ) := K z.1.toNNReal ω z.2

def energy (K : Field Ω) (t : ℝ≥0) (ω : Ω) := (pathEnergy K t ω).toReal

def cov (H K : Field Ω) (t : ℝ≥0) (ω : Ω) :=
  ∫ z, readAt H ω z * readAt K ω z ∂slab t

variable {K : Field Ω} {H : Fin d → Field Ω}

theorem read_meas (h : PredictableField F K) (ω : Ω) : Measurable (readAt K ω) := by
  have hm : @Measurable (ℝ × ℝ) _ _ F.predictable (fun z => (z.1.toNNReal,ω)) :=
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_const).mono
      le_rfl (predictable_le_ambient F)
  exact h.comp (hm.prodMk measurable_snd)

theorem path_eq (h : PredictableField F K) (t : ℝ≥0) (ω : Ω) :
    pathEnergy K t ω = ∫⁻ z, ‖readAt K ω z ^ 2‖ₑ ∂slab t := by
  unfold slab
  rw [lintegral_prod _ (((read_meas h ω).pow_const 2).eNorm.aemeasurable)]
  rfl

theorem energy_eq (h : PredictableField F K) (t : ℝ≥0) (ω : Ω) :
    energy K t ω = ∫ z, readAt K ω z ^ 2 ∂slab t := by
  rw [energy,path_eq h,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) ((read_meas h ω).pow_const 2).aestronglyMeasurable]
  simp only [Real.eNorm_eq_ofReal (sq_nonneg _)]

theorem read_two (h : PredictableField F K) (t : ℝ≥0) (ω : Ω) :
    MemLp (readAt K ω) 2 (slab t) ↔ pathEnergy K t ω ≠ ∞ := by
  rw [memLp_two_iff_integrable_sq (read_meas h ω).aestronglyMeasurable,path_eq h,
    ← lt_top_iff_ne_top,← hasFiniteIntegral_iff_eNorm]
  exact ⟨fun hi => hi.2, fun hf => ⟨((read_meas h ω).pow_const 2).aestronglyMeasurable,hf⟩⟩

theorem local_mix (hp : ∀ i, PredictableField F (H i))
    (hl : ∀ i, LocallySquareIntegrable P (H i)) (c : Fin d → ℝ) :
    LocallySquareIntegrable P (mix H c) := by
  intro t
  filter_upwards [ae_all_iff.mpr fun i => hl i t] with ω h
  rw [← read_two (pred_mix hp c)]
  exact memLp_finsetSum Finset.univ fun i _ => ((read_two (hp i) t ω).mpr (h i)).const_mul (c i)

def gramPath (H : Fin d → Field Ω) (c b : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∑ i, ∑ j, c i * b j * cov (H i) (H j) t ω

theorem gram_eq (hp : ∀ i, PredictableField F (H i)) (c b : Fin d → ℝ)
    (t : ℝ≥0) (ω : Ω) (h : ∀ i, pathEnergy (H i) t ω ≠ ∞) :
    cov (mix H c) (mix H b) t ω = gramPath H c b t ω := by
  let g (i j : Fin d) (z : ℝ × ℝ) :=
    c i * b j * (readAt (H i) ω z * readAt (H j) ω z)
  have hi (i j : Fin d) : Integrable (g i j) (slab t) :=
    (((read_two (hp i) t ω).mpr (h i)).integrable_mul
      ((read_two (hp j) t ω).mpr (h j))).const_mul _
  have he (z) : readAt (mix H c) ω z * readAt (mix H b) ω z = ∑ i, ∑ j, g i j z := by
    simp only [readAt,mix,Finset.sum_mul_sum,g]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold cov gramPath
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _


theorem path_finite (hl : ∀ i, LocallySquareIntegrable P (H i)) :
    ∀ᵐ ω ∂P, ∀ t i, pathEnergy (H i) t ω ≠ ∞ := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun n : ℕ => hl i n] with ω h
  intro t i
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ne_top_of_le_ne_top (h i n) (pathEnergy_mono _ _ hn.le)

theorem energy_gram (hp : ∀ i, PredictableField F (H i))
    (hl : ∀ i, LocallySquareIntegrable P (H i)) (c : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∀ t, energy (mix H c) t ω = gramPath H c c t ω := by
  filter_upwards [path_finite hl] with ω h t
  rw [← gram_eq hp c c t ω (h t), energy_eq (pred_mix hp c)]
  simp only [cov, sq]

omit m in
theorem gram_symm (H : Fin d → Field Ω) (c b : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :
    gramPath H c b t ω = gramPath H b c t ω := by
  unfold gramPath
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (c j) (b i)]
  simp only [cov,mul_comm (readAt (H j) ω _) (readAt (H i) ω _)]

omit m in
theorem gram_polar (H : Fin d → Field Ω) (c b : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :
    gramPath H (c+b) (c+b) t ω =
      gramPath H c c t ω + gramPath H b b t ω + 2 * gramPath H c b t ω := by
  rw [two_mul]
  conv_rhs => rhs; rhs; rw [gram_symm]
  simp only [gramPath,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Theory05.Walsh
