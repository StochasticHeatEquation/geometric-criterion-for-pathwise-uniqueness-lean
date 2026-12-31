import Unified.Theory12.LocalEnergy

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable [F.IsRightContinuous] [F.IsComplete P]

def nativeGrid (h : LocalCell W μ T ξ γ X) (s : ℝ) (ω : Ω) (j : sites n) :=
  localIntegral W (site_pred (local_pred h) j) (h.localSquare j) (min s T).toNNReal ω

theorem nativeGrid_meas (h : LocalCell W μ T ξ γ X) (j : sites n) :
    Measurable (fun p : ℝ × Ω => nativeGrid h p.1 p.2 j) := by
  have e := localIntegral_spec W (site_pred (local_pred h) j) (h.localSquare j)
  exact ((continuous_pred e.2.2.1.adapted e.1.1).mono (predictable_le_ambient F) le_rfl).comp
    ((measurable_fst.min measurable_const).real_toNNReal.prodMk measurable_snd)

theorem nativeGrid_zero (h : LocalCell W μ T ξ γ X) (s : ℝ) (hs : s ≤ 0) (ω : Ω) (j : sites n) :
    nativeGrid h s ω j = 0 := by
  unfold nativeGrid
  rw [Real.toNNReal_of_nonpos ((min_le_left s T).trans hs),(localIntegral_spec _ _ _).2.1]
  rfl

theorem block_eq (hn : 0 < n) (j : sites n) :
    blockNoise T ξ γ X j =ᵐ[planeNoise P]
      gate T ξ γ (stopField (fun _ => ⊤) (cellField X)) j := by
  filter_upwards [noise_time_ne P] with z hz
  by_cases ht : z.1 ∈ Ico 0 T
  · have hh : z.1 ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht.1 hz.symm,ht.2⟩
    by_cases hy : z.2.2 ∈ tile n j.val
    · simp only [gate,blockNoise,before,ite_eq_left ht,Set.indicator_of_mem hy,burn,frame_value,
        ite_eq_left hh,stopField,cellField,stair_inside (i := j) ((tile_iff hn _ _).mp hy),
        Real.toNNReal_pos,hh.1,le_top,and_self,ite_true]
    · simp [gate,blockNoise,before,ht,hy]
  · have hh : z.1 ∉ Ioo 0 T := fun e => ht ⟨e.1.le,e.2⟩
    simp [gate,blockNoise,before,ht,burn_confined T ξ γ _ z hh]

variable [IsFiniteMeasure μ]

theorem local_grid_L2 (rule : GridStopRule W) (hn : 0 < n) (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : LocalCell W μ T ξ γ X) :
    MemLp (frame T (cellField X)) 2 (planeNoise P) := by
  rcases hT.eq_or_lt with he|ht
  · have hz : frame T (cellField X) = 0 := by
      ext z
      simp [frame_value,← he]
    rw [hz]
    exact MemLp.zero
  exact local_grid_energy rule hn ht hξ hg hg' h

/-- Direct reads of the *original* local primitive at the clipped real clock.
At s = 0 it vanishes, and at every s ≥ T the same terminal value is used. -/
theorem nativeGrid_reads (rule : GridStopRule W) (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : LocalCell W μ T ξ γ X)
    (j : sites n) (s : ℝ) :
    Reads W (fun ω => nativeGrid h s ω j) (fun z => before s z.1 (blockNoise T ξ γ X j z)) := by
  let σ := capTime (fun _ : Ω => ⊤) T
  have hs : IsStoppingTime F σ := by
    rw [show σ = (fun _ => (T.toNNReal : WithTop ℝ≥0)) by funext ω; exact min_eq_right le_top]
    exact isStoppingTime_const F T.toNNReal
  have hb := block_eq (P := P) (X := X) (T := T) (ξ := ξ) (γ := γ) hn j
  have he := hb.trans (gate_eq hn hT j)
  have ha : frame T (stopField (fun _ => ⊤) (cellField X)) = frame T (cellField X) := by
    ext z
    by_cases hz : z.1 ∈ Ioo 0 T
    · simp only [frame_value,ite_eq_left hz,stopField]
      exact ite_eq_left ⟨Real.toNNReal_pos.mpr hz.1,le_top⟩
    · simp [frame_value,hz]
  have hf := local_grid_L2 rule hn hT hξ hg hg' h
  rw [← ha] at hf
  have hi := (gate_L2 (burn_L2 hξ hg hg' hf) j).ae_eq (gate_eq hn hT j)
  obtain ⟨Y,_,hy,hw⟩ := simultaneous_stop rule (site_pred (local_pred h) j) (h.localSquare j) hs hi
  refine reads_congr (window_read _ hi he (min s T) (hy _)) ?_ (ae_of_all _ fun z => ?_)
  · filter_upwards [hw] with ω hω
    exact hω _ (le_min le_top (WithTop.coe_le_coe.mpr (Real.toNNReal_mono (min_le_right s T))))
  · simp only [before,blockNoise,mem_Ico,lt_min_iff]
    split_ifs <;> grind

theorem nativeCellLaw_of_rule (rule : GridStopRule W) (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : LocalCell W μ T ξ γ X) :
    CellLaw W μ T ξ γ X (nativeGrid h) where
  pred := local_pred h
  path := ae_of_all _ h.cont
  measurable := nativeGrid_meas h
  equation := by
    filter_upwards [h.equation] with ω hw
    intro t ht i
    simpa only [driftPath,gen_test,nativeGrid,min_eq_left ht.2] using hw t ht i
  noise := nativeGrid_reads rule hn hT hξ hg hg' h

theorem nativeCellLaw (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (h : LocalCell W μ T ξ γ X) :
    CellLaw W μ T ξ γ X (nativeGrid h) :=
  nativeCellLaw_of_rule (base_rule W) hn hT hξ hg hg' h

end Unified.Theory12
