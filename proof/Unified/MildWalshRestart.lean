import Unified.MildGaussianBase
import Unified.Restart

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F) {H : ℝ≥0 → Ω → ℝ → ℝ}
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

def after (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :=
  if τ ω < t then H t ω x else 0

include hτ in
theorem after_pred (h : PredictableField F H) : PredictableField F (after τ H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have he : {p : ℝ≥0 × Ω | τ p.2 < p.1} = (Ioi (0:ℝ≥0) ×ˢ univ) \
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ ↑(τ p.2)} := by
    ext p
    simp only [mem_ofPred_eq,Set.mem_sdiff,mem_prod,mem_univ,and_true,mem_Ioi,WithTop.coe_le_coe]
    have : 0 ≤ τ p.2 := bot_le
    grind
  have hm : MeasurableSet {p : ℝ≥0 × Ω | τ p.2 < p.1} := he.symm ▸
    (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) MeasurableSet.univ).diff
      (predictable_stochasticInterval hτ)
  exact Measurable.ite (measurable_fst (β := ℝ) hm) h measurable_const

omit [IsProbabilityMeasure P] in
theorem after_local (τ : Ω → ℝ≥0) (hL : LocallySquareIntegrable P H) :
    LocallySquareIntegrable P (after τ H) := by
  intro t
  filter_upwards [hL t] with ω hw
  refine (lt_of_le_of_lt (lintegral_mono fun s => lintegral_mono fun x => ?_) (lt_top_iff_ne_top.mpr hw)).ne
  unfold after
  split <;> simp

variable {σ : Ω → WithTop ℝ≥0}
include hτ in
omit [IsProbabilityMeasure P] in
theorem after_mem (_hs : IsStoppingTime F σ)
    (hf : MemLp (zeroExtendField (stopField σ H)) 2 (volume.prod (P.prod volume))) :
    MemLp (zeroExtendField (stopField σ (after τ H))) 2 (volume.prod (P.prod volume)) := by
  apply (hf.sub (stopField_memLp hτ hf)).ae_eq
  filter_upwards with p
  simp only [Pi.sub_apply,zeroExtendField,stopField,after,WithTop.coe_le_coe]
  split_ifs <;> simp_all; grind

theorem after_sub (h : PredictableField F H) (hs : IsStoppingTime F σ)
    (hf : MemLp (zeroExtendField (stopField σ H)) 2 (volume.prod (P.prod volume))) (T : ℝ≥0) :
    integralUpTo W ((after_pred hτ h).stopField hs) (after_mem hτ hs hf) T =
      integralUpTo W (h.stopField hs) hf T -
      integralUpTo W ((h.stopField hs).stopField hτ) (stopField_memLp hτ hf) T := by
  unfold integralUpTo predictableIntegral
  rw [← map_sub]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp (after_mem hτ hs hf) 0 T).toLp _ =
    (timeWindow_memLp hf 0 T).toLp _ - (timeWindow_memLp (stopField_memLp hτ hf) 0 T).toLp _
  rw [← MemLp.toLp_sub]
  apply MemLp.toLp_congr
  filter_upwards with p
  simp only [Pi.sub_apply,zeroExtendField,timeWindow,stopField,after,WithTop.coe_le_coe]
  split_ifs <;> simp_all; grind

omit m in
theorem stop_cont {Y : ℝ≥0 → Ω → ℝ} (hy : ∀ ω, Continuous (fun t => Y t ω))
    (σ : Ω → WithTop ℝ≥0) (ω : Ω) : Continuous (fun t => stoppedProcess Y σ t ω) := by
  unfold stoppedProcess
  cases h : σ ω with
  | top => simp only [min_eq_left le_top]; exact hy ω
  | coe s =>
    simp only [← WithTop.coe_min]
    exact (hy ω).comp (continuous_id.min continuous_const)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem local_after_at (h : PredictableField F H) (hL : LocallySquareIntegrable P H)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, localIntegral W (after_pred hτ h) (after_local τ hL) t ω =
      localIntegral W h hL t ω - localIntegral W h hL (min t (τ ω)) ω := by
  have hl := (localIntegral_spec W h hL).1
  have ha (n : ℕ) := localIntegral_agrees_stop W (after_pred hτ h) (after_local τ hL)
    (h.isStoppingTime_energyStop n) (after_mem hτ (h.isStoppingTime_energyStop n) (h.memLp_energyStop n)) t
  have hb (n : ℕ) := integralUpTo_stopped_ae W (h.stopField (h.isStoppingTime_energyStop n))
    (h.memLp_energyStop n) hτ (hl.2 n) (stop_cont hl.1 _) t
  have hc (n : ℕ) := Lp.coeFn_sub
    (integralUpTo W (h.stopField (h.isStoppingTime_energyStop n)) (h.memLp_energyStop n) t)
    (integralUpTo W ((h.stopField (h.isStoppingTime_energyStop n)).stopField hτ)
      (stopField_memLp hτ (h.memLp_energyStop n)) t)
  filter_upwards [(hL.isLocalizingSequence h).tendsto_top, ae_all_iff.mpr ha,
    ae_all_iff.mpr hb, ae_all_iff.mpr hc, ae_all_iff.mpr fun n => hl.2 n t] with ω ht hu hv hw hx
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  rw [hu n hn.le,after_sub W hτ h (h.isStoppingTime_energyStop n) (h.memLp_energyStop n), hw n,Pi.sub_apply,
    ← hx n,hv n,stoppedProcess_eq_of_le hn.le]
  have hk : (↑(min t (τ ω)) : WithTop ℝ≥0) ≤ energyStop H n ω :=
    (WithTop.coe_le_coe.mpr (min_le_left ..)).trans hn.le
  simp only [stoppedProcess,← WithTop.coe_min]
  exact congrArg (_ - ·) (stoppedProcess_eq_of_le hk)

theorem local_after (h : PredictableField F H) (hL : LocallySquareIntegrable P H) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W (after_pred hτ h) (after_local τ hL) t ω =
      localIntegral W h hL t ω - localIntegral W h hL (min t (τ ω)) ω := by
  filter_upwards [ae_all_iff.mpr fun i => local_after_at W hτ h hL (denseSeq ℝ≥0 i)] with ω hw
  have hc := (localIntegral_spec W h hL).1.1 ω
  exact congrFun ((denseRange_denseSeq ℝ≥0).equalizer
    ((localIntegral_spec W (after_pred hτ h) (after_local τ hL)).1.1 ω)
    (hc.sub (hc.comp (continuous_id.min (continuous_const (y := τ ω))))) (funext hw))

variable {W} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem Solution.restart_stop (h : Solution W γ μ X u) (f : ℝ → ℝ) (hf : IsTest f) :
    let H := integrand γ u (fun p => f p.2)
    let hH : PredictableField F H :=
      predictable_integrand h.paths.predictable γ (hf.1.continuous.measurable.comp measurable_snd)
    ∃ hL : LocallySquareIntegrable P (after τ H), ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t →
      IntegrableOn (drift X f ω) (Ioc (τ ω : ℝ) (t : ℝ)) volume ∧
      pair (X t ω) f = pair (X (τ ω) ω) f +
        (1/2 : ℝ) * (∫ s in Ioc (τ ω : ℝ) (t : ℝ), drift X f ω s) +
        Real.sqrt 2 * localIntegral W (after_pred hτ hH) hL t ω := by
  intro H hH
  obtain ⟨hL,he⟩ := h.increments f hf
  refine ⟨after_local τ hL,?_⟩
  filter_upwards [he,local_after W hτ hH hL] with ω hw ha t ht
  rw [ha t,min_eq_right ht]
  exact hw _ _ ht

end Unified.Gaussian
