import Unified.Theory12.GridRows

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable {u : ℝ≥0 → Ω → ℝ → ℝ} {η : ℝ} [IsFiniteMeasure μ]

def gridStart (n : ℕ) (μ : Measure ℝ) (T : ℝ) (p : ℝ × ℝ) :=
  ∫ y, gridImpulse n T 0 y p ∂μ

theorem gridStart_eq (n : ℕ) (μ : Measure ℝ) {p : ℝ × ℝ} (hp : p ∈ slab T) :
    gridStart n μ T p = startValue n μ p.1 p.2 := by
  have he : p + (-(0:ℝ), (0:ℝ)) = p := by ext <;> simp
  simp only [gridStart,gridImpulse,he,Set.indicator_of_mem hp,startValue]

theorem gridStart_L2 (μ : Measure ℝ) [IsFiniteMeasure μ] (hn : 0 < n) (hT : 0 < T) :
    Integrable (fun p => gridStart n μ T p ^ 2) := by
  apply starts_integrable (K := fun y p => gridImpulse n T 0 y p)
  · have hq : Measurable (fun z : ℝ × ℝ × ℝ => z.2 + (-(0:ℝ),(0:ℝ))) :=
      measurable_snd.add measurable_const
    unfold Function.uncurry gridImpulse Set.indicator
    exact Measurable.ite (hq (slab_measurable T))
      (density_joint n hq.fst hq.snd measurable_fst) measurable_const
  · have hh := grid_square hn hT (le_refl 0) (measurable_const (a := (0:ℝ))) measurable_id
      (measurable_const (a := (1:ℝ))) (μ := μ) (integrable_const _)
    simpa only [damped,weight,zero_mul,neg_zero,Real.exp_zero,one_mul,mul_one,id_eq] using hh

def gridBound (n : ℕ) (P : Measure Ω) (μ : Measure ℝ) (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ p ∂volume, (∫ ω, row (frame T u) p ω ^ 2 ∂P) ≤
    2 * gridStart n μ T p ^ 2 + 2 * ∫ z, (gridImpulse n T z.1 z.2.2 p * burn T ξ γ u z) ^ 2 ∂planeNoise P

theorem absorb_grid (hn : 0 < n) (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hη : 0 ≤ η) (hsmall : 2 * dampCost T η * lipSq ξ γ < 1/2)
    (hu : PredictableField F u) (hi : MemLp (frame T u) 2 (planeNoise P))
    (hr : gridBound n P μ T ξ γ u) :
    energy P 0 (frame T u) ≤ (4 * ∫ p, gridStart n μ T p ^ 2) / weight η T := by
  obtain ⟨ha,he⟩ := energy_rows (weighted_mem hi (frame_confined _ _) hη)
  have hf := (weighted_mem (burn_L2 hξ hg hg' hi) (burn_confined _ _ _ _) hη)
  have hb := grid_row_integrable hn hT hη measurable_fst measurable_snd.snd (burn_meas T ξ γ hu) hf
  have hb' := damped_estimate hn hT hη measurable_fst measurable_snd.snd (burn_meas T ξ γ hu) hf
  have hc := hb'.trans (mul_le_mul_of_nonneg_left (burn_energy hξ hg hg' hη hi)
    (dampCost_nonneg T η))
  have hd : energy P η (frame T u) ≤ 2 * (∫ p, gridStart n μ T p ^ 2) +
      2 * (dampCost T η * (lipSq ξ γ * energy P η (frame T u))) := by
    rw [he] at hc ⊢
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((gridStart_L2 μ hn hT).const_mul 2) (hb.const_mul 2)]
    apply integral_mono_ae ha (((gridStart_L2 μ hn hT).const_mul 2).add (hb.const_mul 2))
    filter_upwards [hr] with p hp
    by_cases h : p ∈ slab T
    · refine (mul_le_mul_of_nonneg_left hp (weight_pos _ _).le).trans ?_
      rw [mul_add, mul_left_comm _ 2 (∫ z, (gridImpulse n T z.1 z.2.2 p * burn T ξ γ u z) ^ 2 ∂planeNoise P)]
      exact add_le_add (mul_le_of_le_one_left (by positivity) (weight_le hη h.1.1.le)) le_rfl
    · have hz : row (frame T u) p = 0 := funext fun ω =>
        frame_confined T u (p.1,ω,p.2) fun hh => h ⟨hh,Set.mem_univ _⟩
      simp only [hz,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        integral_zero,mul_zero]
      exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (mul_nonneg (weight_pos _ _).le (integral_nonneg fun _ => sq_nonneg _)))
  apply (le_div_iff₀ (weight_pos η T)).mpr
  rw [mul_comm]
  refine (energy_lower hi (frame_confined _ _) hη).trans ?_
  nlinarith only [hd,mul_le_mul_of_nonneg_right hsmall.le (energy_nn P η (frame T u))]

end Unified.Theory12
