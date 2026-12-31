import Unified.Theory09.Transfer
import Unified.Theory09.Mollifier

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Theory09

/-- The approximants and the limit may both charge the diagonal. These
three coefficients can include the clock density and physical mark scale.
For the second variation of B(ξ) times the quadratic statistic the three
coefficients before scaling are B''−4B'+6B, 4B'−8B and 2B at zero. -/
def combination {Ω : Type*} (ν : Ω → Measure ℝ) (y A D E : Ω → ℝ)
    (F : ℝ → ℝ → ℝ) (ω : Ω) :=
  A ω * meanPair (ν ω) F + D ω * meanCross (ν ω) F (y ω) + E ω * F (y ω) (y ω)

theorem gaussian_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Ω → Measure ℝ) (hν : ∀ᵐ ω ∂μ, IsProbabilityMeasure (ν ω))
    (y : Ω → ℝ) {A D E : Ω → ℝ}
    (ha : Integrable A μ) (hd : Integrable D μ) (he : Integrable E μ)
    {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hs : ∀ n, Continuous (Function.uncurry (F n))) (hb : ∀ n x z, |F n x z| ≤ 1)
    (ht : ∀ x z, Tendsto (fun n => F n x z) atTop (𝓝 (G x z)))
    (hmeas : ∀ n, AEStronglyMeasurable (combination ν y A D E (F n)) μ) :
    Tendsto (fun n => ∫ ω, combination ν y A D E (F n) ω ∂μ)
      atTop (𝓝 (∫ ω, combination ν y A D E G ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ hmeas ((ha.abs.add hd.abs).add he.abs) ?_ ?_
  · intro n
    filter_upwards [hν] with ω hw
    obtain ⟨h₁,h₂,h₃⟩ := (mark_inputs (ν ω) (y ω) hs hb ht).1 n
    rw [Real.norm_eq_abs,combination]
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h₁
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h₂
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h₃
  · filter_upwards [hν] with ω hw
    obtain ⟨hp,hc,hv⟩ := (mark_inputs (ν ω) (y ω) hs hb ht).2
    exact ((hp.const_mul (A ω)).add (hc.const_mul (D ω))).add (hv.const_mul (E ω))

/-- The same kernel controls the terminal test even when the mass
overshoots its stopping threshold. The multiplier need only be in L¹. -/
theorem terminal_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ν : Ω → Measure ℝ) (hν : ∀ᵐ ω ∂μ, IsProbabilityMeasure (ν ω))
    {A : Ω → ℝ} (ha : Integrable A μ)
    {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hs : ∀ n, Continuous (Function.uncurry (F n))) (hb : ∀ n x z, |F n x z| ≤ 1)
    (ht : ∀ x z, Tendsto (fun n => F n x z) atTop (𝓝 (G x z)))
    (hmeas : ∀ n, AEStronglyMeasurable (fun ω => A ω * meanPair (ν ω) (F n)) μ) :
    Tendsto (fun n => ∫ ω, A ω * meanPair (ν ω) (F n) ∂μ)
      atTop (𝓝 (∫ ω, A ω * meanPair (ν ω) G ∂μ)) := by
  simpa [combination] using gaussian_limit ν hν (fun _ => 0) ha
    (integrable_zero Ω ℝ μ) (integrable_zero Ω ℝ μ) hs hb ht
    (fun n => by unfold combination; simpa using hmeas n)

/-- Both passes are available: finite tensors at each fixed smoothing and
the dilated smooth kernels themselves, with the same global unit bound. -/
theorem smoothing_sequence {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1)
    {η : ℕ → ℝ} (he : ∀ n, 0 < η n) (ht : Tendsto η atTop (𝓝 0)) :
    let F := fun n x y => smoothCusp l (dilate φ (η n)) (x-y)
    (∀ n, Continuous (Function.uncurry (F n))) ∧ (∀ n x y, |F n x y| ≤ 1) ∧
    (∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (exp (-l*|x-y|)))) ∧
    ∀ n, ∃ P : ℕ → ℝ → ℝ → ℝ, (∀ k, SmoothSum (P k)) ∧
      (∀ k x y, |P k x y| ≤ 1) ∧ ∀ x y, Tendsto (fun k => P k x y) atTop (𝓝 (F n x y)) := by
  have h n := dilate_data hc hk hn hi (he n)
  refine ⟨fun n => ?_,fun n x y => ?_,fun x y => ?_,fun n => ?_⟩
  · have hd : Continuous (smoothCusp l (dilate φ (η n))) :=
      continuous_iff_continuousAt.mpr fun x => (cusp_deriv l (h n).1 (h n).2.1 x).continuousAt
    exact hd.comp (continuous_fst.sub continuous_snd)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h n
    exact cusp_unit l h₁ h₂ hl h₃ h₄ _
  · exact (smooth_limit hc hk hn hi hl (x-y)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall he⟩)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h n
    exact cusp_tensors l h₁ h₂ hl h₃ h₄

#print axioms gaussian_limit
#print axioms terminal_limit
#print axioms smoothing_sequence
end Unified.Theory09
