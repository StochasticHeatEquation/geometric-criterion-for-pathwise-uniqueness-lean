import Unified.Theory12.FreeRows

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {T η ξ γ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {W : WhiteNoise P F} {u : ℝ≥0 → Ω → ℝ → ℝ}

def lipSq (ξ γ : ℝ) := 2 * (γ * ξ ^ (γ-1))^2

omit m in
theorem burn_sq (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (T : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :
    burn T ξ γ u z ^ 2 ≤ lipSq ξ γ * frame T u z ^ 2 := by
  have hz : frame T (fun _ _ _ => 0) z = (0:ℝ) := by rw [frame_value]; split <;> rfl
  have he : burn T ξ γ (fun _ _ _ => 0) z = (0:ℝ) := by simp [burn,hz,sigma0_zero]
  have hh := burn_lip hξ hg hg' T u (fun _ _ _ => 0) z
  rw [he,hz,sub_zero,sub_zero] at hh
  exact hh

omit [IsProbabilityMeasure P] in
theorem burn_energy (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hη : 0 ≤ η)
    (hi : MemLp (frame T u) 2 (planeNoise P)) :
    energy P η (burn T ξ γ u) ≤ lipSq ξ γ * energy P η (frame T u) := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono (weighted_mem (burn_L2 hξ hg hg' hi) (burn_confined _ _ _ _) hη)
    ((weighted_mem hi (frame_confined _ _) hη).const_mul _)
  intro z
  change weight η z.1 * burn T ξ γ u z ^ 2 ≤ lipSq ξ γ * (weight η z.1 * frame T u z ^ 2)
  rw [mul_left_comm (lipSq ξ γ)]
  exact mul_le_mul_of_nonneg_left (burn_sq hξ hg hg' T u z) (weight_pos _ _).le

def rowBound (P : Measure Ω) (μ : Measure ℝ) (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ p ∂volume, (∫ ω, row (frame T u) p ω ^ 2 ∂P) ≤
    2 * initialHeat μ T p ^ 2 + 2 * ∫ z, ray T ξ γ u p z ^ 2 ∂planeNoise P

theorem absorb_row (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hη : 0 ≤ η) (hsmall : 2 * dampCost T η * lipSq ξ γ < 1/2)
    (hu : PredictableField F u) (hi : MemLp (frame T u) 2 (planeNoise P))
    (hr : rowBound P μ T ξ γ u) :
    energy P 0 (frame T u) ≤ (4 * ∫ p, initialHeat μ T p ^ 2) / weight η T := by
  obtain ⟨ha,he⟩ := energy_rows (weighted_mem hi (frame_confined _ _) hη)
  obtain ⟨hb,hb'⟩ := free_cost hT hη measurable_fst measurable_snd.snd
    (burn_meas T ξ γ hu) (weighted_mem (burn_L2 hξ hg hg' hi) (burn_confined _ _ _ _) hη)
  have hc := hb'.trans (mul_le_mul_of_nonneg_left (burn_energy hξ hg hg' hη hi)
    (dampCost_nonneg T η))
  have hd : energy P η (frame T u) ≤ 2 * (∫ p, initialHeat μ T p ^ 2) +
      2 * (dampCost T η * (lipSq ξ γ * energy P η (frame T u))) := by
    rw [he] at hc ⊢
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((initialHeat_L2 μ hT).const_mul 2) (hb.const_mul 2)]
    apply integral_mono_ae ha (((initialHeat_L2 μ hT).const_mul 2).add (hb.const_mul 2))
    filter_upwards [hr] with p hp
    by_cases h : p ∈ slab T
    · refine (mul_le_mul_of_nonneg_left hp (weight_pos _ _).le).trans ?_
      rw [mul_add, mul_left_comm _ 2 (∫ z, ray T ξ γ u p z ^ 2 ∂planeNoise P)]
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

variable [F.IsRightContinuous] [F.IsComplete P]

omit [IsFiniteMeasure μ] in
theorem stopped_rows (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : PredictableField F u) (hl : LocalLine W μ T ξ γ u) (k : ℕ) :
    rowBound P μ T ξ γ (stopField (energyStop u k) u) := by
  let τ := energyStop u k
  let v := stopField τ u
  have ht := hu.isStoppingTime_energyStop k
  have hv := hu.stopField ht
  have hi := frame_stop_L2 (P := P) T hu k
  filter_upwards [hl,ray_sections hT hv (burn_L2 hξ hg hg' hi),frame_sections hi hv]
    with p hp hj hm
  by_cases hs : p ∈ slab T
  · obtain ⟨Y,hy,ha⟩ := clip_read (hp hs) (ray_causal T ξ γ u p) ht (by rw [clip_ray]; exact hj)
    rw [clip_ray] at hy
    let U (ω : Ω) := Y ω + lineStart μ p
    have he : Reads W (fun ω => U ω - lineStart μ p) (ray T ξ γ v p) :=
      reads_congr hy (ae_of_all _ fun _ => add_sub_cancel_right _ _) EventuallyEq.rfl
    rw [initialHeat_eq μ hs]
    refine reads_upper he ?_ hm
    filter_upwards [ha] with ω hw
    change row (frame T v) p ω ^ 2 ≤ U ω ^ 2
    by_cases hh : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω
    · have hd : row (frame T v) p ω = row (frame T u) p ω := by
        simp only [row,frame_value,ite_eq_left hs.1,v,stopField]
        exact ite_eq_left ⟨Real.toNNReal_pos.mpr hs.1.1,hh⟩
      rw [hd,show U ω = row (frame T u) p ω from (eq_sub_iff_add_eq.mp (hw hh).symm)]
    · have hd : row (frame T v) p ω = 0 := by
        simp only [row,frame_value,ite_eq_left hs.1,v,stopField]
        exact ite_eq_right (fun hx => hh hx.2)
      rw [hd,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
  · have hz : row (frame T v) p = 0 := funext fun ω =>
      frame_confined T v (p.1,ω,p.2) fun hh => hs ⟨hh,Set.mem_univ _⟩
    change (∫ ω, row (frame T v) p ω ^ 2 ∂P) ≤ _
    simp only [hz,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

end Unified.Theory12
