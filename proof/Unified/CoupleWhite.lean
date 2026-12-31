import Unified.CoupleWhiteGrid

/-! The canonical energy stops commute with pullback. This gives an
all-times identity for the continuous local Walsh versions and transports
the original tested Gaussian equation with its √2 normalization. -/
open MeasureTheory Set Filter Topology SheTheorem TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {f : Δ → Ω} {W : WhiteNoise P F} {V : WhiteNoise Q G}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ} {μ : FiniteMeasure ℝ}

theorem walsh_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (he : ∀ A, (fun ω => W.value A (f ω)) =ᵐ[Q] V.value A)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H) (hl : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂Q, ∀ t, localIntegral W h hl t (f ω) =
      localIntegral V (white_pred ha h) (white_local hf hl) t ω := by
  have k := white_pred ha h
  have kl := white_local hf hl
  have eq (t : ℝ≥0) : ∀ᵐ ω ∂Q,
      localIntegral W h hl t (f ω) = localIntegral V k kl t ω := by
    have hs (n : ℕ) :
        (fun ω => (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n))
          (h.memLp_energyStop n) t : Ω → ℝ) (f ω)) =ᵐ[Q]
        (integralUpTo V (k.stopField (k.isStoppingTime_energyStop n))
          (k.memLp_energyStop n) t : Δ → ℝ) :=
      White.predictable_lift hf ha he ((h.stopField (h.isStoppingTime_energyStop n)).timeWindow 0 t)
        (timeWindow_memLp (h.memLp_energyStop n) 0 t)
        (timeWindow_memLp (k.memLp_energyStop n) 0 t)
    filter_upwards [(kl.isLocalizingSequence k).tendsto_top,ae_all_iff.mpr hs,
      hf.quasiMeasurePreserving.ae (ae_all_iff.mpr fun n => (localIntegral_spec W h hl).1.2 n t),
      ae_all_iff.mpr fun n => (localIntegral_spec V k kl).1.2 n t] with ω hw hi hu hj
    obtain ⟨n,hn⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have heq := (hu n).trans ((hi n).trans (hj n).symm)
    have hn' : (t : WithTop ℝ≥0) ≤ energyStop H n (f ω) := hn.le
    rw [stoppedProcess_eq_of_le hn',stoppedProcess_eq_of_le hn.le] at heq
    exact heq
  filter_upwards [ae_all_iff.mpr fun n => eq (denseSeq ℝ≥0 n)] with ω hw
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W h hl).1.1 (f ω)) ((localIntegral_spec V k kl).1.1 ω) (funext hw))

open Shift Gaussian

theorem dynamic_pull (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (he : ∀ A, (fun ω => W.value A (f ω)) =ᵐ[Q] V.value A)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {K : ℝ≥0 → Δ → ℝ → ℝ} {φ : ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ}
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (hD : Dynamics P ξ X φ (fun t ω => Real.sqrt 2 * localIntegral W h hl t ω))
    (k : PredictableField G K) (heq : K = fun t ω => H t (f ω)) :
    ∃ kl : LocallySquareIntegrable Q K,
      Dynamics Q (ξ ∘ f) (fun t ω => X t (f ω)) φ
        (fun t ω => Real.sqrt 2 * localIntegral V k kl t ω) := by
  subst K
  refine ⟨white_local hf hl,?_⟩
  filter_upwards [hf.quasiMeasurePreserving.ae hD,walsh_lift hf ha he h hl] with ω hω hv
  refine ⟨hω.1,fun t => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hω.2 t
  rw [hv t] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem white_start_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (he : ∀ A, (fun ω => W.value A (f ω)) =ᵐ[Q] V.value A)
    {ξ : Ω → FiniteMeasure ℝ} (h : WhiteStart W γ ξ X u) :
    WhiteStart V γ (ξ ∘ f) (fun t ω => X t (f ω)) (fun t ω => u t (f ω)) := by
  have hp := paths_lift hf ha h.1.paths
  refine ⟨⟨h.1.admissible,hp,?_⟩,fixed_lift hf h.2⟩
  intro φ hφ
  obtain ⟨hl,hw⟩ := h.1.equation φ hφ
  have hg := predictable_integrand h.1.paths.predictable γ
    (hφ.1.continuous.measurable.comp measurable_snd)
  exact dynamic_pull hf ha he hg hl hw (predictable_integrand hp.predictable γ
    (hφ.1.continuous.measurable.comp measurable_snd)) rfl

theorem white_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (he : ∀ A, (fun ω => W.value A (f ω)) =ᵐ[Q] V.value A)
    (h : Gaussian.Solution W γ μ X u) :
    Gaussian.Solution V γ μ (fun t ω => X t (f ω)) (fun t ω => u t (f ω)) :=
  white_start_iff.mpr ⟨h.nonzero,white_start_lift hf ha he (white_start_iff.mp h).2⟩

end Unified.Couple
