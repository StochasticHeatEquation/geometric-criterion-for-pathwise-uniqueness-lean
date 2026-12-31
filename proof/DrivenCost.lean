import DiscState

/-! One additive step is square integrable and contracts after discounting
and the prescribed Lipschitz feedback. The same W occurs in both reads. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} {T η : ℝ} {B C x y : ℝ × Ω × ℝ → ℝ}

def Response (W : WhiteNoise P F) (μ : Measure ℝ) (T : ℝ) (n : ℕ)
    (B x : ℝ × Ω × ℝ → ℝ) : Prop :=
  ∀ p ∈ slab T, Reads W (fun ω => row x p ω - startValue n μ p.1 p.2)
    (fun z => gridImpulse n T z.1 z.2.2 p * B z)

theorem response_mem (hn : 0 < n) (ht : 0 < T)
    (mb : Measurable B) (cb : confined T B) (ib : MemLp B 2 (planeNoise P))
    (mx : Measurable x) (cx : confined T x) (hx : Response W μ T n B x) :
    MemLp x 2 (planeNoise P) := by
  have h : Integrable (feed P n T B) := by
    have hh := grid_row_integrable hn ht (le_refl 0) measurable_fst measurable_snd.snd mb
      (weighted_mem ib cb le_rfl)
    simp only [weight,zero_mul,neg_zero,Real.exp_zero,one_mul] at hh
    exact hh
  refine row_to_L2 mx (((gridStart_L2 μ hn ht).const_mul 2).add (h.const_mul 2)) ?_
  filter_upwards with p
  by_cases hp : p ∈ slab T
  · have j := hx p hp
    have hi := reads_moment j
    refine ⟨hi,?_⟩
    simp only [Pi.add_apply,gridStart_eq n μ hp]
    exact reads_upper j (ae_of_all _ fun _ => le_rfl) hi
  · have he : row x p = 0 := funext fun ω => cx (p.1,ω,p.2) fun h => hp ⟨h,mem_univ _⟩
    rw [he]
    refine ⟨MemLp.zero,?_⟩
    simp only [Pi.zero_apply,Pi.add_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (feed_nn _ _ _ _ _))

omit [IsFiniteMeasure μ] in
theorem response_diff (hx : Response W μ T n B x) (hy : Response W μ T n C y)
    {p : ℝ × ℝ} (hp : p ∈ slab T) :
    (∫ ω, row (x-y) p ω ^ 2 ∂P) = feed P n T (B-C) p := by
  have h : Reads W (row (x-y) p) (fun z => gridImpulse n T z.1 z.2.2 p * (B-C) z) := by
    refine reads_congr (reads_sub (hx p hp) (hy p hp)) (ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun z => ?_)
    · simp [row]
    · simp only [Pi.sub_apply,mul_sub]
  exact (reads_second h).2

omit [IsFiniteMeasure μ] in
theorem response_cost (hn : 0 < n) (ht : 0 < T) (hη : 0 ≤ η)
    (mb : Measurable (B-C)) (cb : confined T (B-C)) (ib : MemLp (B-C) 2 (planeNoise P))
    (cx : confined T (x-y)) (ix : MemLp (x-y) 2 (planeNoise P))
    (hx : Response W μ T n B x) (hy : Response W μ T n C y) :
    energy P η (x-y) ≤ dampCost T η * energy P η (B-C) := by
  obtain ⟨hm,he⟩ := energy_rows (weighted_mem ix cx hη)
  have hb := weighted_mem ib cb hη
  have hu := grid_row_integrable hn ht hη measurable_fst measurable_snd.snd mb hb
  rw [he]
  refine le_trans (integral_mono_ae hm hu ?_)
    (damped_estimate hn ht hη measurable_fst measurable_snd.snd mb hb)
  filter_upwards with p
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos _ _).le
  by_cases hp : p ∈ slab T
  · exact (response_diff hx hy hp).le
  · have he : row (x-y) p = 0 := funext fun ω =>
      cx (p.1,ω,p.2) fun h => hp ⟨h,mem_univ _⟩
    rw [he]
    simp only [Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
    exact integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure P] in
theorem feedback_cost (hη : 0 ≤ η) {L : ℝ}
    (cx : confined T (x-y)) (ix : MemLp (x-y) 2 (planeNoise P))
    (cb : confined T (B-C)) (ib : MemLp (B-C) 2 (planeNoise P))
    (h : ∀ z, (B z - C z)^2 ≤ L * (x z - y z)^2) :
    energy P η (B-C) ≤ L * energy P η (x-y) := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono (weighted_mem ib cb hη) ((weighted_mem ix cx hη).const_mul _)
  intro z
  simp only [Pi.sub_apply]
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (h z) (weight_pos _ _).le

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.response_mem
#print axioms Unified.Theory12.DC30.response_mem
#check Unified.Theory12.DC30.response_cost
#print axioms Unified.Theory12.DC30.response_cost
