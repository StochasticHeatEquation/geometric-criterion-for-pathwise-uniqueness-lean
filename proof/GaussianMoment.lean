import GaussianLinear
import Unified.Theory12.Unstop

/-! Random bounded linear coefficient. Adaptation of Theory12.StopMoment
and Unstop at 710c9d1. Absorb the stopped moments before removing the stop. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {T B η : ℝ} {c : ℝ × Ω × ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}

def lr (T : ℝ) (c : ℝ × Ω × ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (p : ℝ × ℝ) (z : ℝ × Ω × ℝ) :=
  freeImpulse T z.1 z.2.2 p * (c z * frame T u z)

def LinearLocal (W : WhiteNoise P F) [F.IsRightContinuous] [F.IsComplete P] (μ : Measure ℝ) (T : ℝ) (c : ℝ × Ω × ℝ → ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ p ∂volume, p ∈ slab T → LocalRead W p.1.toNNReal
    (fun ω => row (frame T u) p ω - lineStart μ p) (lr T c u p)

omit m in
theorem lr_causal (T : ℝ) (c : ℝ × Ω × ℝ → ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) : causal p.1.toNNReal (lr T c u p) := by
  intro z hz
  by_cases he : z.1 ∈ Set.Ioo 0 T
  · have hn : p + (-z.1,(0:ℝ)) ∉ slab T := by
      intro hh
      have ha : 0 < p.1 + -z.1 := hh.1.1
      exact hz ⟨Real.toNNReal_pos.mpr he.1,Real.toNNReal_mono (by linarith)⟩
    simp [lr,freeImpulse,hn]
  · simp [lr,frame_confined T u z he]

omit m in
theorem clip_lr (τ : Ω → WithTop ℝ≥0) (T : ℝ) (c : ℝ × Ω × ℝ → ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ × ℝ) :
    clip τ (lr T c u p) = lr T c (stopField τ u) p := by
  ext z
  simp only [clip,lr,frame_value,stopField]
  split_ifs <;> simp

omit m in
theorem act_confined (T : ℝ) (c : ℝ × Ω × ℝ → ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) : confined T (c * frame T u) := fun z hz => by
  simp [frame_confined T u z hz]

omit [IsProbabilityMeasure P] in
theorem act_mem (mc : Measurable c) (bc : ∀ z, |c z| ≤ B) (hu : PredictableField F u)
    (hi : MemLp (frame T u) 2 (planeNoise P)) : MemLp (c * frame T u) 2 (planeNoise P) := by
  refine hi.of_le_mul (c := B)
    (mc.mul (window_pred T hu).measurable_zeroExtend).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (c z)]
    exact mul_le_mul_of_nonneg_right (bc z) (norm_nonneg _)

omit [IsProbabilityMeasure P] in
theorem act_energy (mc : Measurable c) (bc : ∀ z, |c z| ≤ B) (hu : PredictableField F u)
    (hη : 0 ≤ η) (hi : MemLp (frame T u) 2 (planeNoise P)) :
    energy P η (c * frame T u) ≤ B^2 * energy P η (frame T u) := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono (weighted_mem (act_mem mc bc hu hi) (act_confined _ _ _) hη)
    ((weighted_mem hi (frame_confined _ _) hη).const_mul _)
  intro z
  change weight η z.1 * (c z * frame T u z) ^ 2 ≤ B^2 * (weight η z.1 * frame T u z ^ 2)
  rw [mul_left_comm (B^2),mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr ((bc z).trans (le_abs_self B))) (sq_nonneg _)) (weight_pos _ _).le

theorem lr_sections (hT : 0 < T) (mc : Measurable c) (hu : PredictableField F u)
    (hi : MemLp (c * frame T u) 2 (planeNoise P)) :
    ∀ᵐ p ∂volume, MemLp (lr T c u p) 2 (planeNoise P) := by
  have hh := free_rows hT measurable_fst measurable_snd.snd
    (mc.mul (window_pred T hu).measurable_zeroExtend) hi
  filter_upwards [hh.2.prod_left_ae] with p hp
  exact (memLp_two_iff_integrable_sq
    (hh.1.comp measurable_prodMk_right).aestronglyMeasurable).mpr hp


def linBound (P : Measure Ω) (μ : Measure ℝ) (T : ℝ) (c : ℝ × Ω × ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ p ∂volume, (∫ ω, row (frame T u) p ω ^ 2 ∂P) ≤
    2 * initialHeat μ T p ^ 2 + 2 * ∫ z, lr T c u p z ^ 2 ∂planeNoise P

theorem lin_absorb (hT : 0 < T) (mc : Measurable c) (bc : ∀ z, |c z| ≤ B)
    (hη : 0 ≤ η) (hsmall : 2 * dampCost T η * (B^2) < 1/2)
    (hu : PredictableField F u) (hi : MemLp (frame T u) 2 (planeNoise P))
    (hr : linBound P μ T c u) :
    energy P 0 (frame T u) ≤ (4 * ∫ p, initialHeat μ T p ^ 2) / weight η T := by
  obtain ⟨ha,he⟩ := energy_rows (weighted_mem hi (frame_confined _ _) hη)
  obtain ⟨hb,hb'⟩ := free_cost hT hη measurable_fst measurable_snd.snd
    (mc.mul (window_pred T hu).measurable_zeroExtend) (weighted_mem (act_mem mc bc hu hi) (act_confined _ _ _) hη)
  have hc := hb'.trans (mul_le_mul_of_nonneg_left (act_energy mc bc hu hη hi)
    (dampCost_nonneg T η))
  have hd : energy P η (frame T u) ≤ 2 * (∫ p, initialHeat μ T p ^ 2) +
      2 * (dampCost T η * ((B^2) * energy P η (frame T u))) := by
    rw [he] at hc ⊢
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((initialHeat_L2 μ hT).const_mul 2) (hb.const_mul 2)]
    apply integral_mono_ae ha (((initialHeat_L2 μ hT).const_mul 2).add (hb.const_mul 2))
    filter_upwards [hr] with p hp
    by_cases h : p ∈ slab T
    · refine (mul_le_mul_of_nonneg_left hp (weight_pos _ _).le).trans ?_
      rw [mul_add, mul_left_comm _ 2 (∫ z, lr T c u p z ^ 2 ∂planeNoise P)]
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
theorem lin_stopped (hT : 0 < T) (mc : Measurable c) (bc : ∀ z, |c z| ≤ B)
    (hu : PredictableField F u) (hl : LinearLocal W μ T c u) (k : ℕ) :
    linBound P μ T c (stopField (energyStop u k) u) := by
  let τ := energyStop u k
  let v := stopField τ u
  have ht := hu.isStoppingTime_energyStop k
  have hv := hu.stopField ht
  have hi := frame_stop_L2 (P := P) T hu k
  filter_upwards [hl,lr_sections hT mc hv (act_mem mc bc hv hi),frame_sections hi hv]
    with p hp hj hm
  by_cases hs : p ∈ slab T
  · obtain ⟨Y,hy,ha⟩ := clip_read (hp hs) (lr_causal T c u p) ht (by rw [clip_lr]; exact hj)
    rw [clip_lr] at hy
    let U (ω : Ω) := Y ω + lineStart μ p
    have he : Reads W (fun ω => U ω - lineStart μ p) (lr T c v p) :=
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

theorem lin_moment (hT : 0 < T) (mc : Measurable c) (bc : ∀ z, |c z| ≤ B)
    (hu : PredictableField F u) (hi : LocallySquareIntegrable P u) (hl : LinearLocal W μ T c u) :
    MemLp (frame T u) 2 (planeNoise P) := by
  have hh := ((dampCost_limit hT).const_mul 2).mul_const ((B^2))
  rw [mul_zero,zero_mul] at hh
  obtain ⟨η,hη,hm⟩ := ((eventually_ge_atTop 0).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hb (k : ℕ) : (∫ z, frame T (stopField (energyStop u k) u) z ^ 2 ∂planeNoise P) ≤
      (4 * ∫ p, initialHeat μ T p ^ 2) / weight η T := by
    have hh' := lin_absorb hT mc bc hη hm (hu.stopField (hu.isStoppingTime_energyStop k))
      (frame_stop_L2 T hu k) (lin_stopped hT mc bc hu hl k)
    simpa only [energy,weight,zero_mul,neg_zero,Real.exp_zero,one_mul] using hh'
  apply (memLp_two_iff_integrable_sq (window_pred T hu).measurable_zeroExtend.aestronglyMeasurable).mpr
  exact (fatou_bound (fun k => (frame_stop_L2 T hu k).integrable_sq)
    (fun _ => ae_of_all _ fun _ => sq_nonneg _) (stopped_converges T hu hi)
    tendsto_const_nhds (Eventually.of_forall hb)).1

omit [IsFiniteMeasure μ] in
theorem lin_unstop (hT : 0 < T) (mc : Measurable c) (bc : ∀ z, |c z| ≤ B)
    (hu : PredictableField F u) (hi : MemLp (frame T u) 2 (planeNoise P))
    (hl : LinearLocal W μ T c u) : LineReads W μ T c (frame T u) := by
  filter_upwards [hl,lr_sections hT mc hu (act_mem mc bc hu hi)] with p hp hj
  exact fun ht => unclip_read (hp ht) (lr_causal T c u p) hj

end Unified.Theory12.DC30
end
