import Unified.Theory12.ZeroGrid

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable [F.IsRightContinuous] [F.IsComplete P] {J Y K : ℝ≥0 → Ω → sites n → ℝ}
    {ν : Measure ℝ}

theorem sigma0_nonneg (hξ : 0 < ξ) (hg : 0 ≤ γ) (r : ℝ) : 0 ≤ sigma0 ξ γ r := by
  unfold sigma0
  exact sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left (le_max_left _ _)) hg)

theorem sigma0_lipschitz (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    LipschitzWith (γ * ξ ^ (γ-1)).toNNReal (sigma0 ξ γ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,Real.coe_toNNReal _ (show 0 ≤ γ * ξ ^ (γ-1) by positivity)]
  exact sigma0_lip hξ hg hg' x y

theorem site_as_grid (hT : 0 ≤ T) (hg : 0 ≤ γ) (h : SiteEquation W μ T ξ γ X J) :
    ShiftedGrid W (1/n) T.toNNReal (fun i : sites n => tile n i.val) 1 (sigma0 ξ γ) 0 X J where
  adapted := h.adapted
  cont := h.cont
  localNoise := by
    intro i
    have he : signal (tile n i.val) (1/n) 1 (sigma0 ξ γ) (fun t ω => X t ω i) =
        siteSource ξ γ X i := by
      ext r ω y
      simp [signal,siteSource]
    change SiteNoise W (tile n i.val) (1/n) 1 (sigma0 ξ γ)
      (fun t ω => X t ω i) (fun t ω => J t ω i)
    unfold SiteNoise
    rw [he]
    exact ⟨_,h.integral i⟩
  integral := by
    filter_upwards [h.equation,site_initial hT hg h] with ω hw hz
    intro t ht i
    have hh : (t:ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (Real.coe_toNNReal _ hT).le
    simpa only [heatDrift,pushPath,pushTerm,Pi.zero_apply,zero_mul,
      intervalIntegral.integral_zero,add_zero,(hz i).2,show (t:ℝ).toNNReal = t by simp] using
      hw t ⟨t.coe_nonneg,hh⟩ i

theorem site_order (hn : 0 < n) (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : SiteEquation W μ T ξ γ X J) (hv : SiteEquation W ν T ξ γ Y K)
    (hseed : ∀ i, seed n μ i ≤ seed n ν i) :
    ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, ∀ i, X t ω i ≤ Y t ω i := by
  refine shift_order (by positivity) (fun _ => measurableSet_Ico) (fun i => by simp)
    (fun _ => zero_le_one) (sigma0_nonneg hξ hg) (sigma0_lipschitz hξ hg hg')
    (fun _ _ => le_rfl) (fun _ => measurable_const) (fun _ => ⟨0,fun _ => le_rfl⟩)
    (site_as_grid hT hg hu) (site_as_grid hT hg hv) ?_
  filter_upwards [site_initial hT hg hu,site_initial hT hg hv] with ω ha hb
  intro i
  rw [(ha i).2,(hb i).2]
  exact hseed i

theorem site_nonneg (hn : 0 < n) (hT : 0 ≤ T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : SiteEquation W μ T ξ γ X J) :
    ∀ᵐ ω ∂P, ∀ t ≤ T.toNNReal, ∀ i, 0 ≤ X t ω i := by
  refine shifted_nonneg (by positivity) (fun _ => measurableSet_Ico)
    (fun i => by simp) (fun _ => zero_le_one) (sigma0_nonneg hξ hg)
    (sigma0_zero ξ γ) (sigma0_lipschitz hξ hg hg') (fun _ _ => le_rfl)
    (fun _ => measurable_const) (fun _ => ⟨0,fun _ => le_rfl⟩) (site_as_grid hT hg h) ?_
  filter_upwards [site_initial hT hg h] with ω hw
  intro i
  rw [(hw i).2,seed]
  positivity

end Unified.Theory12
