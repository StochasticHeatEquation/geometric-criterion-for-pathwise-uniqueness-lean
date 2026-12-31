import Unified.DotTakeover.G04Laplace.G04DualCompareDefectR3

open MeasureTheory Set Filter Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.CompareBound

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0}
  {T : ℝ≥0}
variable {f : ℝ →ᵇ ℝ} {μ : FiniteMeasure ℝ} {v : Paths.Field Ω}
  {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}

/-- The actual stopped occupation is absolutely continuous against the original
deterministic time-space window, including a crossing jump's physical endpoint. -/
theorem occupation_ac (ω : Ω) :
    occ α v σ T ω ≪ ((volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod volume) := by
  have he : ((volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod volume) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioc (0:ℝ) (T:ℝ) ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  unfold occ
  apply (withDensity_absolutelyContinuous _ _).trans
  apply Measure.absolutelyContinuous_of_le
  apply Measure.restrict_mono _ le_rfl
  exact Set.prod_mono (Ioc_subset_Ioc_right (show (endTime T σ ω:ℝ) ≤ T by
    exact_mod_cast min_le_left T ((σ ω).untopD T))) subset_rfl

/-- All error payments are integrated against the actual physical stopped
occupation from R24 and the original forward law Q. The only conditional
input here, not claimed proved by this lemma, is the forward q-moment bound
uniform on the interior time window. The result is exactly proportional to B. -/
theorem stopped_gap_integral_ae [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
    {Q : Measure S} (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    {q : ℝ} (hq : b.index < q) (hqα : q < α)
    (u : S → ℝ × ℝ → ℝ) (w : Ω → S → ℝ × ℝ → ℝ)
    (hun : ∀ ξ p, 0 ≤ u ξ p) (hw : ∀ ω ξ p, w ω ξ p ∈ Icc (0:ℝ) 1)
    (M : ℝ≥0∞)
    (hm : ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod volume,
        (∫⁻ ξ, ENNReal.ofReal ((u ξ p)^q) ∂Q) ≤ M) :
    (∫⁻ ω, ∫⁻ p, ∫⁻ ξ,
      ENNReal.ofReal (w ω ξ p * ((u ξ p)^b.index - b.symbol ε (u ξ p))) ∂Q
        ∂occ α v σ T ω ∂P) ≤
      ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index)) * M * ENNReal.ofReal B := by
  let K := ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index))
  have hk : K ≠ ∞ := ENNReal.ofReal_ne_top
  have hq2 := hqα.le.trans h.stopped.alpha.2
  have hp (ω : Ω) :
      (∫⁻ p, ∫⁻ ξ, ENNReal.ofReal (w ω ξ p *
          ((u ξ p)^b.index - b.symbol ε (u ξ p))) ∂Q ∂occ α v σ T ω) ≤
      K * M * occ α v σ T ω univ := by
    calc
      _ ≤ ∫⁻ p, K*M ∂occ α v σ T ω := by
        apply lintegral_mono_ae
        filter_upwards [(occupation_ac (α:=α) (v:=v) (σ:=σ) (T:=T) ω).ae_le hm] with p hpM
        refine (lintegral_mono (fun ξ => weighted_gap_le b h.stopped.eps.1 hq hq2
          (hun ξ p) (hw ω ξ p).1 (hw ω ξ p).2)).trans ?_
        rw [lintegral_const_mul' _ _ hk]
        exact mul_le_mul_of_nonneg_left hpM bot_le
      _ = _ := by simp
  refine (lintegral_mono_ae (g:=fun _ => K * M * ENNReal.ofReal B) ?_).trans_eq ?_
  · filter_upwards [h.stopped.cap] with ω hc
    exact (hp ω).trans (mul_le_mul_of_nonneg_left hc bot_le)
  · simp [K]

#print axioms occupation_ac
#print axioms stopped_gap_integral_ae
end G04.Dual.CompareBound
