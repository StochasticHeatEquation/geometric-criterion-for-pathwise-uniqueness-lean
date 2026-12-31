import Unified.Theory05.ProductMoment

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

namespace Tilt

/-- Analytic continuation only for the fixed deterministic-clock projections.
This doesn't assume any complex stochastic calculus under the new law. -/
def transform (X : Ω → ℝ) (P : Measure Ω) (q : ℝ) (z : ℂ) :=
  Complex.exp (-(z^2) * q / 2) * complexMGF X P z

theorem entire {X : Ω → ℝ} (q : ℝ)
    (hi : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) P) :
    AnalyticOnNhd ℂ (transform X P q) univ := by
  intro z _
  have hx : AnalyticAt ℂ (complexMGF X P) z :=
    analyticAt_complexMGF (mem_interior_iff_mem_nhds.mpr (Eventually.of_forall hi))
  unfold transform
  exact AnalyticAt.mul (by fun_prop) hx

theorem transform_real (X : Ω → ℝ) (q a : ℝ) :
    transform X P q a = Complex.ofReal (∫ ω, Real.exp (a * X ω - a^2 * q / 2) ∂P) := by
  have he : (∫ ω, Real.exp (a * X ω - a^2 * q / 2) ∂P) =
      discount q a * mgf X P a := by
    rw [mgf,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [discount,← Real.exp_add]
    congr 1
    ring
  rw [he,transform,complexMGF_ofReal]
  simp [discount,Complex.ofReal_exp]

theorem transform_I (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ) (t : ℝ≥0) :
    transform (X t) P (q t) Complex.I = ∫ ω, fourier X q t ω ∂P := by
  rw [transform,complexMGF,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [fourier,← Complex.exp_add,Complex.I_sq]
  congr 1
  ring

theorem continue_I {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hg : AnalyticOnNhd ℂ g univ) (he : ∀ a : ℝ, f a = g a) :
    f Complex.I = g Complex.I := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hg
    isPreconnected_univ (z₀ := ((0:ℝ):ℂ)) (mem_univ _) ?_ (mem_univ _)
  have hr : ∃ᶠ a : ℝ in 𝓝[≠] 0, f a = g a := .of_forall he
  rw [frequently_iff_seq_forall] at hr ⊢
  obtain ⟨x,hx,heq⟩ := hr
  refine ⟨fun n => x n,?_,heq⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  constructor
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp hx.1
  · simpa using hx.2

variable [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ}

theorem probe_wave (ha : Adapted F X)
    (hm : ∀ a, Martingale (probe X q a) F P) : Martingale (fourier X q) F P := by
  have had : StronglyAdapted F (fourier X q) := by
    intro t
    have hs : Measurable[F t] (fun ω => (X t ω : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (ha t)
    exact (Complex.continuous_exp.measurable.comp
      ((hs.mul measurable_const).add measurable_const)).stronglyMeasurable
  have hi (t) : Integrable (fourier X q t) P :=
    (integrable_const (Real.exp (q t / 2))).mono' ((had t).mono (F.le t)).aestronglyMeasurable
      (ae_of_all _ fun ω => (norm_fourier X q t ω).le)
  refine ⟨had,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable).symm
  intro A hA _
  have hh (u : ℝ≥0) : AnalyticOnNhd ℂ (transform (X u) (P.restrict A) (q u)) univ := by
    apply entire
    intro a
    refine (((hm a).integrable u).const_mul (Real.exp (a^2 * q u / 2))).integrableOn.congr ?_
    exact ae_of_all _ fun ω => by simp [probe,← Real.exp_add]
  rw [← transform_I,← transform_I]
  apply continue_I (hh s) (hh t)
  intro a
  rw [transform_real,transform_real]
  exact congrArg Complex.ofReal ((hm a).setIntegral_eq hst hA)

#print axioms probe_wave
end Tilt
end Theory05.Walsh
