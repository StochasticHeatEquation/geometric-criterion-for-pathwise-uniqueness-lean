import Unified.Theory12.Compare

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {T ξ γ : ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}

def window (T : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (x : ℝ) :=
  if (s:ℝ) ∈ Set.Ioo 0 T then u s ω x else 0

def frame (T : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) := zeroExtendField (window T u)

theorem window_pred (T : ℝ) (hu : PredictableField F u) : PredictableField F (window T u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht := NNReal.continuous_coe.measurable.comp (Picard.predictable_time (F := F))
  exact Measurable.ite ((ht.comp measurable_fst) measurableSet_Ioo) hu measurable_const

omit m in
theorem frame_value (T : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :
    frame T u z = if z.1 ∈ Set.Ioo 0 T then u z.1.toNNReal z.2.1 z.2.2 else 0 := by
  by_cases h : 0 ≤ z.1
  · simp [frame,zeroExtendField,window,h,Real.coe_toNNReal _ h]
  · have h' : ¬ 0 < z.1 := fun h' => h h'.le
    simp [frame,zeroExtendField,h,h']

omit m in
theorem frame_confined (T : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) : confined T (frame T u) := by
  intro z hz
  rw [frame_value,ite_eq_right hz]

def burn (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :=
  Real.sqrt 2 * sigma0 ξ γ (frame T u z)

omit m in
theorem burn_confined (T ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) : confined T (burn T ξ γ u) := by
  intro z hz
  simp [burn,frame_confined T u z hz,sigma0_zero]

theorem burn_meas (T ξ γ : ℝ) (hu : PredictableField F u) : Measurable (burn T ξ γ u) := by
  have hm : Measurable (frame T u) := (window_pred T hu).measurable_zeroExtend
  unfold burn sigma0
  fun_prop

omit [IsProbabilityMeasure P] in
theorem burn_L2 (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hi : MemLp (frame T u) 2 (planeNoise P)) : MemLp (burn T ξ γ u) 2 (planeNoise P) := by
  have h := (response_white_L2 (f := window T u) hξ hg hg' hi).const_mul (Real.sqrt 2)
  rw [extend_response] at h
  simp only [emit,Couple.shifted,Set.indicator_univ] at h
  exact h

omit m in
theorem burn_lip (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (T : ℝ) (u v : ℝ≥0 → Ω → ℝ → ℝ) (z : ℝ × Ω × ℝ) :
    (burn T ξ γ u z - burn T ξ γ v z)^2 ≤
      2 * (γ * ξ ^ (γ-1))^2 * (frame T u z - frame T v z)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (sigma0_lip hξ hg hg' (frame T u z) (frame T v z)) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  unfold burn
  rw [← mul_sub,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem noise_time_ne (P : Measure Ω) [IsProbabilityMeasure P] :
    ∀ᵐ z ∂planeNoise P, z.1 ≠ 0 :=
  Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by simp [ae_iff])

variable {n : ℕ} {W : WhiteNoise P F} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {M : ℝ → Ω → sites n → ℝ}

omit m in
theorem burn_sites (hn : 0 < n) (T ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ)
    (z : ℝ × Ω × ℝ) (hz : z.1 ≠ 0) :
    burn T ξ γ (cellField X) z =
      ∑ j, (1/(n:ℝ)) * before T z.1 (blockNoise T ξ γ X j z) := by
  have hp : (0:ℝ) < n := by positivity
  by_cases ht : z.1 ∈ Set.Ico 0 T
  · have ho : z.1 ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm hz),ht.2⟩
    let v (j : sites n) := Real.sqrt 2 * sigma0 ξ γ (X z.1.toNNReal z.2.1 j)
    have he (j : sites n) : (1/(n:ℝ)) * before T z.1 (blockNoise T ξ γ X j z) =
        (tile n j.val).indicator (fun _ => v j) z.2.2 := by
      by_cases hx : z.2.2 ∈ tile n j.val
      · simp only [before,ht,ite_true,blockNoise,Set.indicator_of_mem hx,v]
        field_simp
      · simp [before,blockNoise,ht,hx]
    simp_rw [he]
    rw [step_single hn, burn,frame_value,ite_eq_left ho]
    by_cases h : cell n z.2.2 ∈ sites n
    · let i : sites n := ⟨cell n z.2.2,h⟩
      unfold cellField
      rw [stair_inside (i := i) (x := z.2.2) rfl,stair_inside (i := i) (x := z.2.2) rfl]
    · simp [cellField,stair_outside h,sigma0_zero]
  · have ho : z.1 ∉ Set.Ioo 0 T := fun h => ht ⟨h.1.le,h.2⟩
    simp [before,ht,burn_confined T ξ γ _ z ho]

theorem site_moment (h : CellLaw W μ T ξ γ X M) (hn : 0 < n) :
    MemLp (burn T ξ γ (cellField X)) 2 (planeNoise P) := by
  have hi := memLp_finsetSum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset (sites n))) =>
    (reads_L2 (h.noise j T)).const_mul (1/(n:ℝ))
  exact hi.ae_eq ((noise_time_ne P).mono fun z hz => (burn_sites hn T ξ γ X z hz).symm)

end Unified.Theory12
