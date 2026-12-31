import Unified.Theory12.Successor
import Unified.Theory12.ErrorBound

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {T η : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {W : WhiteNoise P F}
    {b f r : ℝ × Ω × ℝ → ℝ} {n : ℕ}

def feed (P : Measure Ω) (n : ℕ) (T : ℝ) (r : ℝ × Ω × ℝ → ℝ) (p : ℝ × ℝ) :=
  ∫ z, (gridImpulse n T z.1 z.2.2 p * r z)^2 ∂planeNoise P

theorem feed_nn (P : Measure Ω) (n : ℕ) (T : ℝ) (r : ℝ × Ω × ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ feed P n T r p := integral_nonneg fun _ => sq_nonneg _

def comparison (W : WhiteNoise P F) (μ : Measure ℝ) (T : ℝ) (n : ℕ)
    (b f r : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T →
    Reads W (fun ω => row f p ω - seedError μ n T p)
      (fun z => impulse n T z.1 z.2.2 p * b z + gridImpulse n T z.1 z.2.2 p * r z)

omit [IsFiniteMeasure μ] in
theorem comparison_row (hn : 0 < n) (hT : 0 < T) (hb : Measurable b)
    (hi : MemLp b 2 (planeNoise P)) (hf : confined T f)
    (hc : comparison W μ T n b f r) :
    ∀ᵐ p ∂volume, MemLp (row f p) 2 P ∧ (∫ ω, row f p ω ^ 2 ∂P) ≤
      fixedCost P μ T b n p + 4 * feed P n T r p := by
  filter_upwards [hc, noiseErr_sections hT hn measurable_fst measurable_snd.snd hb hi]
    with p hp hz
  by_cases h : p ∈ slab T
  · exact ⟨reads_moment (hp h),two_costs (hp h) hz⟩
  · have he : row f p = 0 := funext fun ω => hf (p.1,ω,p.2) fun hh => h ⟨hh,Set.mem_univ _⟩
    rw [he]
    refine ⟨MemLp.zero,?_⟩
    simpa using add_nonneg (fixedCost_nn P μ T b n p) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (feed_nn P n T r p))

theorem comparison_L2 (hn : 0 < n) (hT : 0 < T) (hb : Measurable b)
    (hi : MemLp b 2 (planeNoise P)) (hf : confined T f) (hm : Measurable f)
    (hr : Measurable r) (hs : confined T r) (hj : MemLp r 2 (planeNoise P))
    (hc : comparison W μ T n b f r) : MemLp f 2 (planeNoise P) := by
  have hg : Integrable (feed P n T r) := by
    have hd := grid_row_integrable hn hT (le_refl 0) measurable_fst measurable_snd.snd hr
      (weighted_mem hj hs le_rfl)
    simp only [weight,zero_mul,neg_zero,Real.exp_zero,one_mul] at hd
    exact hd
  exact row_to_L2 hm ((fixedCost_int μ hn hT hb hi).add (hg.const_mul 4))
    (comparison_row hn hT hb hi hf hc)

theorem comparison_weight (hn : 0 < n) (hT : 0 < T) (hη : 0 ≤ η)
    (hb : Measurable b) (hi : MemLp b 2 (planeNoise P))
    (hf : confined T f) (hm : MemLp f 2 (planeNoise P))
    (hr : Measurable r) (hs : confined T r) (hj : MemLp r 2 (planeNoise P))
    (hc : comparison W μ T n b f r) :
    energy P η f ≤ (∫ p, fixedCost P μ T b n p) +
      4 * ∫ p : ℝ × ℝ, weight η p.1 * feed P n T r p := by
  obtain ⟨ha,he⟩ := energy_rows (weighted_mem hm hf hη)
  have hg : Integrable (fun p : ℝ × ℝ => weight η p.1 * feed P n T r p) :=
    grid_row_integrable hn hT hη measurable_fst measurable_snd.snd hr (weighted_mem hj hs hη)
  rw [he, ← integral_const_mul, ← integral_add (fixedCost_int μ hn hT hb hi) (hg.const_mul 4)]
  refine integral_mono_ae ha ((fixedCost_int μ hn hT hb hi).add (hg.const_mul 4)) ?_
  filter_upwards [comparison_row hn hT hb hi hf hc] with p hp
  have hw := (weight_pos η p.1).le
  by_cases h : p ∈ slab T
  · refine (mul_le_mul_of_nonneg_left hp.2 hw).trans ?_
    rw [mul_add, mul_left_comm _ 4]
    exact add_le_add (mul_le_of_le_one_left (fixedCost_nn _ _ _ _ _ _) (weight_le hη h.1.1.le))
      le_rfl
  · have hz : row f p = 0 := funext fun ω => hf (p.1,ω,p.2) fun hh => h ⟨hh,Set.mem_univ _⟩
    simp only [hz,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero,mul_zero]
    exact add_nonneg (fixedCost_nn _ _ _ _ _ _) (mul_nonneg (by norm_num)
      (mul_nonneg hw (feed_nn _ _ _ _ _)))

theorem comparison_limit (hT : 0 < T) (hb : Measurable b) (hi : MemLp b 2 (planeNoise P))
    {f r : ℕ → ℝ × Ω × ℝ → ℝ}
    (hf : ∀ n, confined T (f n)) (hm : ∀ n, Measurable (f n))
    (hr : ∀ n, Measurable (r n)) (hs : ∀ n, confined T (r n))
    (hj : ∀ n, MemLp (r n) 2 (planeNoise P))
    (hc : ∀ n, comparison W μ T (n+2) b (f n) (r n))
    {L : ℝ} (hl : ∀ n z, r n z ^ 2 ≤ L * f n z ^ 2) :
    Tendsto (fun n => ∫ z, f n z ^ 2 ∂planeNoise P) atTop (𝓝 0) := by
  have ha (n : ℕ) := comparison_L2 (Nat.succ_pos (n+1)) hT hb hi (hf n) (hm n) (hr n)
    (hs n) (hj n) (hc n)
  have he : Tendsto (fun n => energy P 0 (f n)) atTop (𝓝 0) := by
    refine mild_stability_succ (μ := planeNoise P) (C := 4) (L := L) (E := fun n η => energy P η (f n))
      (R := fun n _ => ∫ p, fixedCost P μ T b (n+2) p) hT (by norm_num)
      measurable_fst measurable_snd.snd hr (fun n _ h => weighted_mem (hj n) (hs n) h)
      (fun _ _ _ => energy_nn _ _ _) (fun n _ h => energy_lower (ha n) (hf n) h)
      (fun _ _ => (fixedCost_limit μ hT hb hi).comp (tendsto_add_atTop_nat 2)) ?_
      (fun n _ h => comparison_weight (Nat.succ_pos (n+1)) hT h hb hi (hf n) (ha n) (hr n)
        (hs n) (hj n) (hc n))
    intro n η hη
    unfold energy
    rw [← integral_const_mul]
    refine integral_mono (weighted_mem (hj n) (hs n) hη)
      ((weighted_mem (ha n) (hf n) hη).const_mul L) ?_
    intro z
    change weight η z.1 * r n z ^ 2 ≤ L * (weight η z.1 * f n z ^ 2)
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hl n z) (weight_pos _ _).le
  simpa [energy,weight] using he

end Unified.Theory12
