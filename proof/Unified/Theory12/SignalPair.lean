import Unified.Theory12.ShiftDrift

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {A : Set ℝ} {l e : ℝ} {b : ℝ → ℝ} {U V M N : ℝ≥0 → Ω → ℝ}
    {L : ℝ≥0} {W : WhiteNoise P F}

def signal (A : Set ℝ) (l e : ℝ) (b : ℝ → ℝ) (U : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  A.indicator (fun _ => Real.sqrt 2 * (e * b (U s ω)) / l) y

omit m in
/-- Cell restriction of white noise. The variance factor for a tile of
length l is precisely 2/l in the standard Brownian normalization. -/
theorem signal_variance (hA : MeasurableSet A) (hl : 0 < l) (hlen : volume.real A = l)
    (U : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    (∫ y, signal A l e b U s ω y ^ 2) = (2/l) * (e * b (U s ω)) ^ 2 := by
  have he (y : ℝ) : signal A l e b U s ω y ^ 2 =
      A.indicator (fun _ => (Real.sqrt 2 * (e * b (U s ω)) / l)^2) y := by
    unfold signal Set.indicator
    split <;> simp
  simp_rw [he]
  rw [integral_indicator hA,setIntegral_const,hlen,smul_eq_mul,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  field_simp

omit [IsProbabilityMeasure P] in
theorem signal_local (hA : MeasurableSet A) (hf : volume A ≠ ⊤) (hb : Continuous b)
    (hc : ∀ ω, Continuous (fun r => U r ω)) (hp : PredictableField F (signal A l e b U)) :
    LocallySquareIntegrable P (signal A l e b U) := by
  intro s
  refine ae_of_all _ fun ω => ?_
  let f (r : ℝ≥0) := Real.sqrt 2 * (e * b (U r ω)) / l
  have h : Continuous f :=
    (continuous_const.mul (continuous_const.mul (hb.comp (hc ω)))).div_const _
  have ht : Continuous (fun r : ℝ => (f r.toNNReal)^2) := by fun_prop
  have hi : IntegrableOn (fun r : ℝ => (f r.toNNReal)^2) (Ioc 0 (s:ℝ)) :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : Integrable (A.indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (s := A) hf).integrable_indicator hA
  have he : MemLp (Couple.Lip.slice (signal A l e b U) ω) 2 (Clock.spaceTime s) := by
    change MemLp (fun p : ℝ × ℝ => A.indicator (fun _ => f p.1.toNNReal) p.2) 2 _
    rw [memLp_two_iff_integrable_sq]
    · refine (Integrable.mul_prod hi hj).congr (ae_of_all _ fun p => ?_)
      simp only [Set.indicator]
      split <;> simp
    · unfold Set.indicator
      exact (Measurable.ite (measurable_snd hA) (h.measurable.comp measurable_fst.real_toNNReal)
        measurable_const).aestronglyMeasurable
  have hw := he.eLpNorm_lt_top
  rw [Couple.Lip.norm_energy hp] at hw
  intro hh
  rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at hw
  exact lt_irrefl _ hw

omit m in
theorem signal_diff (hA : MeasurableSet A) (hf : volume A ≠ ⊤) (hb : LipschitzWith L b)
    (l e : ℝ) (U V : ℝ≥0 → Ω → ℝ) :
    SiteDiff (fun s ω => U s ω - V s ω) (signal A l e b U) (signal A l e b V)
      (|Real.sqrt 2 * e / l| * L) A := by
  refine ⟨by positivity,hA,hf,?_,fun s ω y hy => by simp [signal,hy]⟩
  intro s ω y
  by_cases hy : y ∈ A
  · simp only [signal,Set.indicator_of_mem hy]
    rw [show Real.sqrt 2 * (e * b (U s ω)) / l - Real.sqrt 2 * (e * b (V s ω)) / l =
      Real.sqrt 2 * e / l * (b (U s ω) - b (V s ω)) by ring,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.dist_eq] using hb.dist_le_mul (U s ω) (V s ω)) (abs_nonneg _)
  · simp only [signal,Set.indicator_of_notMem hy,sub_zero,abs_zero]
    positivity

variable [F.IsRightContinuous]

def SiteNoise (W : WhiteNoise P F) (A : Set ℝ) (l e : ℝ) (b : ℝ → ℝ)
    (U M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ p : PredictableField F (signal A l e b U), IsLocalIntegral W p M

theorem paired_signal (hA : MeasurableSet A) (hf : volume A ≠ ⊤) (hb : LipschitzWith L b)
    (hu : Adapted F U) (hv : Adapted F V) (hc : ∀ ω, Continuous (fun r => U r ω))
    (hd : ∀ ω, Continuous (fun r => V r ω))
    (hm : SiteNoise W A l e b U M) (hn : SiteNoise W A l e b V N) :
    CoupledSite W (fun s ω => U s ω - V s ω) M N := by
  obtain ⟨p,hp⟩ := hm
  obtain ⟨q,hq⟩ := hn
  exact ⟨fun t => (hu t).sub (hv t),fun ω => (hc ω).sub (hd ω),_,_,p,q,
    signal_local hA hf hb.continuous hc p,signal_local hA hf hb.continuous hd q,
    hp,hq,_,_,signal_diff hA hf hb l e U V⟩

end Unified.Theory12
