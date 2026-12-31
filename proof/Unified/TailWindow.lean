import Unified.TailVector

/-! A finite-dimensional Walsh integral on (r,T], with optional restriction
to an event known at r. Only the energy on the specified window is needed. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail

variable {Ω E : Type*} [NormedAddCommGroup E]

def window (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if s ∈ Ioc r T then H s ω y else 0

def mask (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → E) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  G.indicator (fun ξ => H s ξ y) ω

def windowEnergy (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :=
  ∫⁻ s in Ioc (r:ℝ) (T:ℝ), ∫⁻ y : ℝ, ‖H s.toNNReal ω y‖ₑ ^ 2

theorem energy_window_eq (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (t : ℝ≥0) (ω : Ω) :
    energy (window r T H) t ω = windowEnergy r (min t T) H ω := by
  unfold energy windowEnergy
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  have hr : 0 ≤ (r:ℝ) := r.val_nonneg
  simp only [indicator,mem_Ioc,window,Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe,
    NNReal.coe_min,le_min_iff]
  split_ifs <;> first | rfl | (solve | simp) | grind

theorem energy_window (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :
    energy (window r T H) T ω = windowEnergy r T H ω := by
  rw [energy_window_eq,min_self]

theorem energy_mask (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → E) (t : ℝ≥0) (ω : Ω) :
    energy (mask G H) t ω = G.indicator (energy H t) ω := by
  by_cases hg : ω ∈ G <;> simp [energy,mask,hg]

theorem energy_window_le (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) (t : ℝ≥0) (ω : Ω) :
    energy (window r T H) t ω ≤ windowEnergy r T H ω := by
  rw [energy_window_eq]
  exact lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (min_le_right _ _)))

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {G : Set Ω} {r T : ℝ≥0} {K : ℝ≥0 → Ω → ℝ → ℝ}

omit m in
theorem scalar_energy (K : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    energy K t ω = pathEnergy K t ω := by
  simp [energy,pathEnergy,spatialEnergy]

theorem scalar_window_local (hf : ∀ᵐ ω ∂P, windowEnergy r T K ω ≠ ∞) :
    LocallySquareIntegrable P (window r T K) := by
  intro t
  filter_upwards [hf] with ω hw
  rw [← scalar_energy]
  exact ne_top_of_le_ne_top hw (energy_window_le _ _ _ _ _)

theorem scalar_mask_local (hl : LocallySquareIntegrable P K) (G : Set Ω) :
    LocallySquareIntegrable P (mask G K) := by
  intro t
  filter_upwards [hl t] with ω hw
  rw [← scalar_energy,energy_mask]
  by_cases hg : ω ∈ G <;> simp [hg,scalar_energy,hw]

omit m in
theorem mask_eq_past (G : Set Ω) (hz : ∀ s ≤ r, ∀ ω y, K s ω y = 0) :
    mask G K = Gaussian.pastField K r G := by
  funext s ω y
  rcases le_or_gt s r with hs|hs
  · simp [mask,Gaussian.pastField,indicator,hz s hs,hs.not_gt]
  by_cases h : ω ∈ G
  · rw [mask,Gaussian.pastField,indicator_of_mem h,indicator_of_mem (show (s,ω) ∈ Ioi r ×ˢ G from ⟨hs,h⟩)]
  rw [mask,Gaussian.pastField,indicator_of_notMem h,indicator_of_notMem (show (s,ω) ∉ Ioi r ×ˢ G from fun hh => h hh.2)]

theorem scalar_mask_window_pred (h : PredictableField F K) (hg : MeasurableSet[F r] G)
    (T : ℝ≥0) : PredictableField F (mask G (window r T K)) := by
  rw [mask_eq_past G (r:=r) (fun s hs ω y => by simp [window,hs.not_gt])]
  exact Gaussian.pastField_pred (h.timeWindow r T) hg

section scalar
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) (h : PredictableField F K) (hl : LocallySquareIntegrable P K)

theorem local_zero_before (hz : ∀ s ≤ r, ∀ ω y, K s ω y = 0) :
    localIntegral W h hl r =ᵐ[P] 0 := by
  have hs := (localIntegral_spec W h hl).1
  have he (n) : ∀ᵐ ω ∂P, stoppedProcess (localIntegral W h hl) (energyStop K n) r ω = 0 := by
    have hn := h.stopField (h.isStoppingTime_energyStop n)
    have hf := h.memLp_energyStop (P := P) n
    have hh := integralUpTo_sub_zero_event W hn hf (show 0 ≤ r from bot_le)
      (A:=univ) MeasurableSet.univ (fun ω _ q hq y => by unfold stopField; split <;> simp [hz q hq.2])
    rw [integralUpTo_zero] at hh
    filter_upwards [hs.2 n r,hh,Lp.coeFn_zero ℝ 2 P] with ω hx hy h0
    exact hx.trans ((hy (mem_univ _)).trans h0)
  filter_upwards [ae_all_iff.mpr he,(hl.isLocalizingSequence h).tendsto_top] with ω hx hw
  obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top r))).exists
  exact (stoppedProcess_eq_of_le hn.le).symm.trans (hx n)

theorem local_mask {J : ℝ≥0 → Ω → ℝ → ℝ} (hj : PredictableField F J)
    (hjl : LocallySquareIntegrable P J) (hg : MeasurableSet[F r] G)
    (hz : ∀ s ≤ r, ∀ ω y, K s ω y = 0) (he : J = mask G K) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W hj hjl t ω = G.indicator (localIntegral W h hl t) ω := by
  have ht (t) : localIntegral W hj hjl t =ᵐ[P] G.indicator (localIntegral W h hl t) := by
    rcases le_total r t with hrt|htr
    · replace he := he.trans (mask_eq_past G hz)
      subst J
      filter_upwards [Gaussian.localIntegral_event W h hl hrt hg,
        local_zero_before W h hl hz] with ω hx hy
      rw [hx]
      by_cases hw : ω ∈ G <;> simp [hw,hy]
    · have hz' : ∀ s ≤ t, ∀ ω y, K s ω y = 0 := fun s hs => hz s (hs.trans htr)
      have hj' : ∀ s ≤ t, ∀ ω y, J s ω y = 0 := by
        intro s hs ω y
        simp [he,mask,indicator,hz' s hs]
      filter_upwards [local_zero_before W h hl hz', local_zero_before W hj hjl hj'] with ω hx hy
      by_cases hw : ω ∈ G <;> simp [hw,hx,hy]
  filter_upwards [ae_all_iff.mpr fun n => ht (denseSeq ℝ≥0 n)] with ω hw
  have hc : Continuous (fun t => G.indicator (localIntegral W h hl t) ω) := by
    by_cases hx : ω ∈ G
    · simpa only [indicator_of_mem hx] using (localIntegral_spec W h hl).1.1 ω
    simp only [indicator_of_notMem hx]
    exact continuous_const
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W hj hjl).1.1 ω) hc (funext hw))

theorem scalar_mask_window (hfin : ∀ᵐ ω ∂P, windowEnergy r T K ω ≠ ∞)
    (hg : MeasurableSet[F r] G) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W (scalar_mask_window_pred h hg T)
      (scalar_mask_local (scalar_window_local hfin) G) t ω =
      G.indicator (localIntegral W (h.timeWindow r T) (scalar_window_local hfin) t) ω := by
  apply local_mask W (h.timeWindow r T) (scalar_window_local hfin) _ _ hg _ rfl
  intro s hs ω y
  simp [timeWindow,hs.not_gt]

end scalar

variable {ι : Type*} [Fintype ι] {H : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ ι}
    (h : ∀ i, PredictableField F (coord H i))

omit m in
theorem coord_window (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ ι) (i : ι) :
    coord (window r T H) i = window r T (coord H i) := by
  funext s ω y
  simp only [coord,window]
  split_ifs <;> rfl

omit m in
theorem coord_mask (G : Set Ω) (H : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ ι) (i : ι) :
    coord (mask G H) i = mask G (coord H i) := by
  funext s ω y
  by_cases hx : ω ∈ G <;> simp [coord,mask,hx]

include h in
theorem window_pred (r T : ℝ≥0) (i : ι) : PredictableField F (coord (window r T H) i) := by
  rw [coord_window]
  exact (h i).timeWindow r T

include h in
theorem mask_window_pred (hg : MeasurableSet[F r] G) (T : ℝ≥0) (i : ι) :
    PredictableField F (coord (mask G (window r T H)) i) := by
  rw [coord_mask,coord_window]
  exact scalar_mask_window_pred (h i) hg T

include h in
theorem window_local (hfin : ∀ᵐ ω ∂P, windowEnergy r T H ω ≠ ∞) (i : ι) :
    LocallySquareIntegrable P (coord (window r T H) i) := by
  intro t
  filter_upwards [hfin] with ω hw
  have he := ne_top_of_le_ne_top hw (energy_window_le r T H t ω)
  rw [energy_eq (window_pred h r T)] at he
  exact ENNReal.sum_ne_top.mp he i (Finset.mem_univ _)

include h in
theorem mask_window_local (hfin : ∀ᵐ ω ∂P, windowEnergy r T H ω ≠ ∞)
    (_hg : MeasurableSet[F r] G) (i : ι) :
    LocallySquareIntegrable P (coord (mask G (window r T H)) i) := by
  rw [coord_mask]
  exact scalar_mask_local (window_local h hfin i) G

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

theorem Z_mask_window (W : WhiteNoise P F) (h : ∀ i, PredictableField F (coord H i))
    (hfin : ∀ᵐ ω ∂P, windowEnergy r T H ω ≠ ∞) (hg : MeasurableSet[F r] G) :
    ∀ᵐ ω ∂P, ∀ t, Z W (mask_window_pred h hg T) (mask_window_local h hfin hg) t ω =
      G.indicator (Z W (window_pred h r T) (window_local h hfin) t) ω := by
  have hz (i) : ∀ s ≤ r, ∀ ω y, coord (window r T H) i s ω y = 0 := by
    intro s hs ω y
    simp [coord_window,window,hs.not_gt]
  filter_upwards [ae_all_iff.mpr fun i => local_mask W
    (window_pred h r T i) (window_local h hfin i) (mask_window_pred h hg T i)
    (mask_window_local h hfin hg i) hg (hz i) (coord_mask G _ i)] with ω hw t
  ext i
  by_cases hh : ω ∈ G <;> simp [Z,hw i t,hh]

end Unified.Tail
#print axioms Unified.Tail.energy_window
#print axioms Unified.Tail.energy_mask
#print axioms Unified.Tail.local_mask
#print axioms Unified.Tail.window_local
#print axioms Unified.Tail.mask_window_local
#print axioms Unified.Tail.Z_mask_window
#print axioms Unified.Tail.scalar_mask_window
