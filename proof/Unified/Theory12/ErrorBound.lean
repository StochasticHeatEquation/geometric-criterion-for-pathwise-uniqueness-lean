import Unified.Theory12.Rows

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {T : ℝ}

theorem reads_upper {W : WhiteNoise P F} {U V : Ω → ℝ} {d : ℝ}
    {H : ℝ × Ω × ℝ → ℝ} (h : Reads W (fun ω => U ω - d) H)
    (hb : ∀ᵐ ω ∂P, V ω ^ 2 ≤ U ω ^ 2) (hv : MemLp V 2 P) :
    (∫ ω, V ω ^ 2 ∂P) ≤ 2*d^2 + 2 * ∫ z, H z ^ 2 ∂planeNoise P := by
  obtain ⟨hi,he⟩ := reads_second h
  have hl := integral_mono_ae hv.integrable_sq
    ((integrable_const (2*d^2)).add (hi.integrable_sq.const_mul 2))
    (hb.mono fun ω hw => hw.trans (show U ω ^ 2 ≤ 2*d^2 + 2*(U ω - d)^2 by
      nlinarith only [sq_nonneg (U ω - 2*d)]))
  simp only [Pi.add_apply] at hl
  rw [integral_add (integrable_const _) (hi.integrable_sq.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul, he] at hl
  exact hl

theorem reads_moment {W : WhiteNoise P F} {U : Ω → ℝ} {d : ℝ}
    {H : ℝ × Ω × ℝ → ℝ} (h : Reads W (fun ω => U ω - d) H) :
    MemLp U 2 P := by
  have hi := (reads_second h).1.add (memLp_const d)
  exact hi.ae_eq (ae_of_all _ fun ω => sub_add_cancel (U ω) d)

theorem two_costs {W : WhiteNoise P F} {U : Ω → ℝ} {d : ℝ}
    {H G : ℝ × Ω × ℝ → ℝ}
    (h : Reads W (fun ω => U ω - d) (fun z => H z + G z))
    (hi : MemLp H 2 (planeNoise P)) :
    (∫ ω, U ω ^ 2 ∂P) ≤ 2*d^2 + 4 * (∫ z, H z ^ 2 ∂planeNoise P) +
      4 * ∫ z, G z ^ 2 ∂planeNoise P := by
  have hg : MemLp G 2 (planeNoise P) := ((reads_L2 h).sub hi).ae_eq
    (ae_of_all _ fun z => add_sub_cancel_left (H z) (G z))
  have hl := integral_mono (reads_L2 h).integrable_sq
    ((hi.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2)) (fun z =>
      show (H z + G z)^2 ≤ 2 * H z ^ 2 + 2 * G z ^ 2 by
        nlinarith only [sq_nonneg (H z - G z)])
  simp only [Pi.add_apply] at hl
  rw [integral_add (hi.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul] at hl
  linarith only [hl, reads_upper h (V := U) (ae_of_all _ fun _ => le_rfl) (reads_moment h)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : α → ℝ × ℝ → ℝ}

theorem starts_integrable [IsFiniteMeasure μ] (hm : Measurable (Function.uncurry K))
    (hi : Integrable (fun z : α × ℝ × ℝ => K z.1 z.2 ^ 2) (μ.prod volume)) :
    Integrable (fun p => (∫ y, K y p ∂μ)^2) := by
  have hj := hi.integral_prod_right.const_mul (μ.real Set.univ)
  refine hj.mono' (hm.stronglyMeasurable.integral_prod_left'.measurable.pow_const
    (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards [hi.prod_left_ae] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact finite_cauchy ((memLp_two_iff_integrable_sq
    (hm.comp measurable_prodMk_right).aestronglyMeasurable).mpr hp)

def seedError (μ : Measure ℝ) (n : ℕ) (T : ℝ) (p : ℝ × ℝ) := ∫ y, impulse n T 0 y p ∂μ

theorem seedError_L2 (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n) (hT : 0 < T) :
    Integrable (fun p => seedError μ n T p ^ 2) := by
  apply starts_integrable (K := fun y p => impulse n T 0 y p)
    (impulse_joint n T measurable_const measurable_fst measurable_snd)
  have hi := noiseErr_integrable hT hn (measurable_const (a := (0:ℝ))) measurable_id
    measurable_const (show MemLp (fun _ : ℝ => (1:ℝ)) 2 μ from memLp_const 1)
  simp only [noiseErr, mul_one, id_eq] at hi
  exact hi

def fixedCost (P : Measure Ω) (μ : Measure ℝ) (T : ℝ)
    (b : ℝ × Ω × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  2 * seedError μ n T p ^ 2 +
    4 * ∫ z, noiseErr n T Prod.fst (fun z => z.2.2) b p z ^ 2 ∂planeNoise P

theorem fixedCost_nn (P : Measure Ω) (μ : Measure ℝ) (T : ℝ)
    (b : ℝ × Ω × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : 0 ≤ fixedCost P μ T b n p :=
  add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

variable {b : ℝ × Ω × ℝ → ℝ}

theorem fixedCost_int (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n) (hT : 0 < T)
    (hb : Measurable b) (hi : MemLp b 2 (planeNoise P)) :
    Integrable (fixedCost P μ T b n) :=
  ((seedError_L2 μ hn hT).const_mul 2).add
    ((noiseErr_integrable hT hn measurable_fst measurable_snd.snd hb hi).integral_prod_right.const_mul 4)

theorem fixedCost_limit (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T)
    (hb : Measurable b) (hi : MemLp b 2 (planeNoise P)) :
    Tendsto (fun n => ∫ p, fixedCost P μ T b n p) atTop (𝓝 0) := by
  have hl := ((start_L2 μ hT).const_mul 2).add
    ((noiseErr_limit hT measurable_fst measurable_snd.snd hb hi).const_mul 4)
  simp only [mul_zero, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold fixedCost
  rw [integral_add ((seedError_L2 μ hn hT).const_mul 2)
    ((noiseErr_integrable hT hn measurable_fst measurable_snd.snd hb hi).integral_prod_right.const_mul 4),
    integral_const_mul,integral_const_mul]
  rfl

end Unified.Theory12
