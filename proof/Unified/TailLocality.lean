import Unified.TailWhite

/-! Pathwise locality of the Hilbert-valued Walsh process for deterministic
time windows and events in the original filtration at the lower endpoint. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]
    {r T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ → E} {G : Set Ω}

theorem Pred.mask_window [MeasurableSpace E] (h : Pred F H) (hG : MeasurableSet[F r] G)
    (T : ℝ≥0) : Pred F (mask G (window r T H)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := measurableSet_predictable_Ioc_prod (𝓕:=F) r T hG
  unfold Pred
  convert Measurable.indicator h (measurable_fst (β:=ℝ) hm) using 1
  ext p
  by_cases hp : p.1.1 ∈ Ioc r T
  · by_cases hw : p.1.2 ∈ G
    · have he : p ∈ Prod.fst ⁻¹' (Ioc r T ×ˢ G) := ⟨hp,hw⟩
      simp only [mask,window,indicator_of_mem hw,indicator_of_mem he,ite_eq_left hp]
    have he : p ∉ Prod.fst ⁻¹' (Ioc r T ×ˢ G) := fun hx => hw hx.2
    simp only [mask,indicator_of_notMem hw,indicator_of_notMem he]
  have he : p ∉ Prod.fst ⁻¹' (Ioc r T ×ˢ G) := fun hx => hp hx.1
  rw [indicator_of_notMem he]
  simp [mask,window,hp]

omit m in
theorem clock_mask_window (G : Set Ω) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    clock 2 0 T (mask G (window r T H)) ω = G.indicator (clock 2 r T H) ω := by
  rw [clock_two]
  change energy (mask G (window r T H)) T ω = _
  rw [energy_mask]
  by_cases hw : ω ∈ G
  · rw [indicator_of_mem hw,indicator_of_mem hw,energy_window,clock_two]
  rw [indicator_of_notMem hw,indicator_of_notMem hw]

theorem clock_window_finite (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  exact ne_top_of_le_ne_top hw
    (lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr (show 0 ≤ r from bot_le))))

theorem clock_mask_window_finite (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (G : Set Ω) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, clock 2 0 T (mask G (window r T H)) ω ≠ ∞ := by
  filter_upwards [clock_window_finite hf r] with ω hw
  rw [clock_mask_window]
  by_cases h : ω ∈ G <;> simp [h,hw]

variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {b : HilbertBasis ι ℝ E} {W : WhiteNoise P F} {h : Pred F H}
  {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞} {hfr : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞}
  {M N : ℝ≥0 → Ω → E}

theorem gaussCoord_after (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (hfr : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)
    (i : ι) : ∀ᵐ ω ∂P, ∀ t, gaussCoord W b h hfr i t ω =
      gaussCoord W b h hf i t ω - gaussCoord W b h hf i (min r t) ω := by
  have ht := isStoppingTime_const F r
  have hp := (component_pred b h i).timeWindow 0 T
  have hl := gaussCoord_local b hf i
  have he : localIntegral W ((component_pred b h i).timeWindow r T) (gaussCoord_local b hfr i) =
      localIntegral W (Gaussian.after_pred (τ:=fun _ => r) ht hp)
        (Gaussian.after_local (fun _ => r) hl) := by
    congr 1
    funext s ω y
    simp only [timeWindow,Gaussian.after,mem_Ioc]
    have : 0 ≤ r := bot_le
    split_ifs <;> grind
  filter_upwards [Gaussian.local_after (τ:=fun _ => r) W ht hp hl] with ω hw t
  unfold gaussCoord
  rw [he,hw t,mul_sub,min_comm]

theorem gaussCoord_mask (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (hG : MeasurableSet[F r] G) (i : ι) :
    ∀ᵐ ω ∂P, ∀ t, gaussCoord W b (h.mask_window hG T) (clock_mask_window_finite hf G r) i t ω =
      G.indicator (gaussCoord W b h (clock_window_finite hf r) i t) ω := by
  have he : timeWindow 0 T (component b (mask G (window r T H)) i) =
      mask G (timeWindow r T (component b H i)) := by
    funext s ω y
    have : 0 ≤ r := bot_le
    by_cases hw : ω ∈ G
    · simp only [timeWindow,component,mask,window,indicator_of_mem hw,mem_Ioc]
      split_ifs <;> first | rfl | (solve | simp) | grind
    simp [timeWindow,component,mask,hw]
  have hz : ∀ s ≤ r, ∀ ω y, timeWindow r T (component b H i) s ω y = 0 :=
    fun s hs ω y => by simp [timeWindow,hs.not_gt]
  filter_upwards [local_mask W ((component_pred b h i).timeWindow r T)
    (gaussCoord_local b (clock_window_finite hf r) i)
    ((component_pred b (h.mask_window hG T) i).timeWindow 0 T)
    (gaussCoord_local b (clock_mask_window_finite hf G r) i) hG hz he] with ω hw t
  by_cases hg : ω ∈ G <;> simp [gaussCoord,hw t,hg]

variable [Countable ι]

theorem Walsh.increments (j : Walsh W b h hf M) (jr : Walsh W b h hfr N) :
    ∀ᵐ ω ∂P, ∀ t, N t ω = M t ω - M (min r t) ω := by
  filter_upwards [j.2.2,jr.2.2,ae_all_iff.mpr (gaussCoord_after W b h hf hfr)] with ω hj hk hw t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_sub_right,hj,hj,hk,hw]

theorem Walsh.masked_increments (j : Walsh W b h hf M) (hG : MeasurableSet[F r] G)
    (k : Walsh W b (h.mask_window hG T) (clock_mask_window_finite hf G r) N) :
    ∀ᵐ ω ∂P, ∀ t, N t ω = G.indicator (fun ξ => M t ξ - M (min r t) ξ) ω := by
  filter_upwards [j.2.2,k.2.2,ae_all_iff.mpr (gaussCoord_mask W b h hf hG),
    ae_all_iff.mpr (gaussCoord_after W b h hf (clock_window_finite hf r))]
    with ω hj hk hm hw t
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hk,hm]
  by_cases hg : ω ∈ G
  · rw [indicator_of_mem hg,indicator_of_mem hg,inner_sub_right,hj,hj,hw]
  rw [indicator_of_notMem hg,indicator_of_notMem hg]
  simp

omit [Countable ι] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] m in
theorem maximum_increment {ω : Ω}
    (he : ∀ t, N t ω = G.indicator (fun ξ => M t ξ - M (min r t) ξ) ω) :
    maximum 0 T N ω = G.indicator (maximum r T M) ω := by
  by_cases hg : ω ∈ G
  · have hn (t) : N t ω = M t ω - M (min r t) ω := by
      rw [he,indicator_of_mem hg]
    have hz : N 0 ω = 0 := by simp [hn]
    rw [indicator_of_mem hg]
    simp only [maximum,hz,sub_zero]
    apply le_antisymm
    · refine iSup₂_le fun s hs => ?_
      rcases le_total r s.toNNReal with hsr|hsr
      · have hx := NNReal.coe_le_coe.mpr hsr
        rw [Real.coe_toNNReal s hs.1] at hx
        exact le_iSup₂_of_le s ⟨hx,hs.2⟩ (by rw [hn,min_eq_left hsr])
      simp [hn,min_eq_right hsr]
    · refine iSup₂_le fun s hs => ?_
      have hp : 0 ≤ s := r.val_nonneg.trans hs.1
      have hx : r ≤ s.toNNReal := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal s hp]; exact hs.1)
      exact le_iSup₂_of_le s ⟨by simpa using hp,hs.2⟩ (by rw [hn,min_eq_left hx])
  simp [maximum,he,hg]

theorem Walsh.maximum_mask (j : Walsh W b h hf M) (hG : MeasurableSet[F r] G)
    (k : Walsh W b (h.mask_window hG T) (clock_mask_window_finite hf G r) N) :
    maximum 0 T N =ᵐ[P] G.indicator (maximum r T M) := by
  filter_upwards [j.masked_increments hG k] with ω hw using maximum_increment hw

end Unified.Tail
#print axioms Unified.Tail.Pred.mask_window
#print axioms Unified.Tail.clock_mask_window
#print axioms Unified.Tail.clock_mask_window_finite
#print axioms Unified.Tail.Walsh.increments
#print axioms Unified.Tail.Walsh.masked_increments
#print axioms Unified.Tail.Walsh.maximum_mask
