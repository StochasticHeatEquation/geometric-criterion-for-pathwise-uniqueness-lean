import GridBanach

/-! Site solutions on every prescribed finite horizon, driven by the same
white noise. The original (unstopped) site-source local integral is used
in the SiteEquation, including at the right endpoint of the horizon. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ : Measure ℝ} {n : ℕ} {T ξ γ : ℝ}
    {X J : ℝ≥0 → Ω → sites n → ℝ}

def nonlinear (T ξ γ : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  Real.sqrt 2 * sigma0 ξ γ (window T H s ω y)

omit m in
theorem nonlinear_eq (T ξ γ : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (nonlinear T ξ γ H) = burn T ξ γ H := by
  funext z
  by_cases h : 0 ≤ z.1
  · simp [zeroExtendField,frame,h,nonlinear,burn]
  · simp [zeroExtendField,frame,h,burn,sigma0_zero]

omit [IsProbabilityMeasure P] in
theorem nonlinear_fb (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Feedback P F T (2 * (γ * ξ ^ (γ-1))^2) (nonlinear T ξ γ) := by
  refine ⟨fun p => ?_,fun _ i => ?_,fun H => ?_,fun H V z => ?_⟩
  · exact (show Measurable (fun r : ℝ => Real.sqrt 2 * sigma0 ξ γ r)
      by unfold sigma0; fun_prop).comp (window_pred T p)
  · rw [nonlinear_eq]
    exact burn_L2 hξ hg hg' i
  · rw [nonlinear_eq]
    exact burn_confined _ _ _ _
  · rw [nonlinear_eq,nonlinear_eq]
    exact burn_lip hξ hg hg' _ _ _ _

variable [F.IsRightContinuous] [F.IsComplete P]

theorem unstop_site {Y : ℝ≥0 → Ω → sites n → ℝ} (hn : 0 < n) (ht : 0 ≤ T)
    (d : AllDriven W μ (burn T ξ γ (cellField X)) Y J)
    (i : MemLp (burn T ξ γ (cellField X)) 2 (planeNoise P))
    (j : sites n) (p : PredictableField F (siteSource ξ γ X j))
    (l : LocallySquareIntegrable P (siteSource ξ γ X j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, J t ω j = localIntegral W p l t ω := by
  let σ := capTime (fun _ : Ω => ⊤) T
  have hs : IsStoppingTime F σ := by
    rw [show σ = (fun _ => (T.toNNReal : WithTop ℝ≥0)) by funext ω; exact min_eq_right le_top]
    exact isStoppingTime_const F T.toNNReal
  have ha : frame T (stopField (fun _ => ⊤) (cellField X)) = frame T (cellField X) := by
    ext z
    by_cases hz : z.1 ∈ Ioo 0 T
    · simp only [frame_value,ite_eq_left hz,stopField]
      exact ite_eq_left ⟨Real.toNNReal_pos.mpr hz.1,le_top⟩
    · simp [frame_value,hz]
  have he : tileIn j (burn T ξ γ (cellField X)) =ᵐ[planeNoise P]
      zeroExtendField (stopField σ (siteSource ξ γ X j)) := by
    have h := gate_eq (P := P) (τ := fun _ => ⊤) (X := X) (ξ := ξ) (γ := γ) hn ht j
    unfold gate burn at h
    rw [ha] at h
    exact h
  have hi := (tile_mem j i).ae_eq he
  obtain ⟨Y,_,hy,hw⟩ := simultaneous_stop (base_rule W) p l hs hi
  have hh (t : ℝ≥0) : ∀ᵐ ω ∂P, t ≤ T.toNNReal → J t ω j = localIntegral W p l t ω := by
    have hv := reads_unique (d.noise j t) (window_read (p.stopField hs) hi he (t:ℝ)
      (hy (t:ℝ).toNNReal))
    rw [Real.toNNReal_coe] at hv
    filter_upwards [hv,hw] with ω hω e
    exact fun h => hω.trans (e _ (le_min le_top (WithTop.coe_le_coe.mpr h))).symm
  filter_upwards [hh 0,ae_all_iff.mpr (fun k => hh (denseSeq ℝ≥0 k))] with ω hz hω
  intro t ht'
  by_cases h0 : t = 0
  · exact h0.symm ▸ hz bot_le
  refine tendsto_nhds_unique (((d.cc ω j).continuousAt.tendsto.comp (near_limit h0)).congr' ?_)
    (((localIntegral_spec W p l).1.1 ω).continuousAt.tendsto.comp (near_limit h0))
  exact Eventually.of_forall fun k => hω (nearIndex k t) ((near_spec k h0).1.le.trans ht')

theorem local_realization (W : WhiteNoise P F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ X J K : ℝ≥0 → Ω → sites n → ℝ, SiteEquation W μ T ξ γ X J ∧
      AllDriven W μ (burn T ξ γ (cellField X)) X K ∧
      MemLp (burn T ξ γ (cellField X)) 2 (planeNoise P) := by
  obtain ⟨X,J,d,ix⟩ := solve_grid W μ hn ht (nonlinear_fb P F hξ hg hg')
  rw [nonlinear_eq] at d
  have p (j) := continuous_pred (d.ad j) (fun ω => d.cont ω j)
  have l (j) := site_local (P := P) (ξ := ξ) hg p d.cont j
  let K := fun t ω j => localIntegral W (site_pred p j) (l j) t ω
  refine ⟨X,K,J,⟨d.ad,d.cont,fun i => (localIntegral_spec W _ (l i)).1,?_⟩,d,burn_L2 hξ hg hg' ix⟩
  have he := ae_all_iff.mpr fun j =>
    unstop_site hn ht.le d (burn_L2 hξ hg hg' ix) j (site_pred p j) (l j)
  filter_upwards [he] with ω hω
  intro t ht' j
  have h := d.full ω T.toNNReal t.toNNReal (Real.toNNReal_mono ht'.2) j
  dsimp only at h
  rw [hω j _ (Real.toNNReal_mono ht'.2)] at h
  simpa only [heatDrift,Pi.zero_apply,add_zero,Real.coe_toNNReal _ ht'.1] using h

theorem site_exists (W : WhiteNoise P F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∃ X J : ℝ≥0 → Ω → sites n → ℝ, SiteEquation W μ T ξ γ X J := by
  obtain ⟨X,J,_,h,_⟩ := local_realization W μ hn ht hξ hg hg'
  exact ⟨X,J,h⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.unstop_site
#print axioms Unified.Theory12.DC30.unstop_site
#check Unified.Theory12.DC30.site_exists
#print axioms Unified.Theory12.DC30.site_exists
