import Unified.Local16.ZoomSmooth

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal
noncomputable section
namespace Unified.Local16.Control

variable {L M : ℝ} {μ : FiniteMeasure ℝ}

universe v

/-- A class of solutions on arbitrary probability spaces, with no choice of driver. -/
abbrev ZoomSolutions := ∀ {Ω : Type v} [_m : MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P], FiniteMeasure ℝ → Paths.Process Ω → Prop

/-- The D=128 single-test consequence of short spatial control.
The upper bound K for |A| is used only for the mass threshold. -/
def OneTestControl (W : ZoomSolutions.{v}) (L B : ℝ) : Prop :=
  ∀ (A f : ℝ → ℝ) (K η : ℝ), IsTest A → IsTest f → (∀ x, |A x| ≤ K) → 0 < η →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧ ∃ p : ℝ, 0 < p ∧
      ∀ {Ω : Type v} [_m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}, pair μ (heatKernel 128) ≤ L → W P μ X →
      p ≤ P.real {ω | |pair (X δ.toNNReal ω) f -
        pair μ (fun x => Real.exp (A x) * f x)| < η ∧
        pair (X δ.toNNReal ω) (heatKernel 64) ≤ B * (1+L) * Real.exp K}

def amplified (f : ℝ → ℝ) (L B M : ℝ) : Set (FiniteMeasure ℝ) :=
  {ν | 1/(4*L) * M ≤ pair ν f ∧ pair ν (heatKernel 64) ≤ B * (1+L) * M}

theorem plateau_pair {A f : ℝ → ℝ} (hM : 1 ≤ M)
    (hA : ∀ x ∈ tsupport f, A x = Real.log M) (μ : FiniteMeasure ℝ) :
    pair μ (fun x => Real.exp (A x) * f x) = M * pair μ f := by
  have he : (fun x => Real.exp (A x) * f x) = fun x => M * f x := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · rw [hA x (subset_closure (show x ∈ Function.support f from hx)),
        Real.exp_log (zero_lt_one.trans_le hM)]
  rw [he,pair,pair,integral_const_mul]

theorem amplify_pair {f : ℝ → ℝ} {ν : FiniteMeasure ℝ}
    (hL : 0 < L) (hM : 1 ≤ M) (hμ : 1/(2*L) ≤ pair μ f)
    (hν : |pair ν f - M * pair μ f| < 1/(4*L)) : 1/(4*L) * M ≤ pair ν f := by
  have h : 0 < 1/(4*L) := by positivity
  rw [show 1/(2*L) = 2 * (1/(4*L)) by field_simp; norm_num] at hμ
  linarith [(abs_lt.mp hν).1, mul_le_mul_of_nonneg_left hμ (zero_le_one.trans hM),
    mul_le_mul_of_nonneg_left hM h.le]

/-- The same probe and both linear constants work for all gains M ≥ 1. -/
theorem amplification_of_short {W : ZoomSolutions.{v}} {B : ℝ} (hL : 0 < L)
    (hne : (zoomBox L).Nonempty) (h : OneTestControl W L B) :
    ∃ R : ℕ, 0 < sInf ((fun μ => pair μ (seed R)) '' zoomBox L) ∧
    ∀ M : ℝ, 1 ≤ M → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
    ∃ p : ℝ, 0 < p ∧ ∀ {Ω : Type v} [_m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {μ : FiniteMeasure ℝ} {X : Paths.Process Ω},
      μ ∈ zoomBox L → W P μ X →
      p ≤ P.real {ω | X δ.toNNReal ω ∈ amplified (seed R) L B M} := by
  obtain ⟨R,hi,hR⟩ := zoom_seed_inf hL hne
  refine ⟨R,hi,fun M hM => ?_⟩
  obtain ⟨A,ha,hb,hc⟩ := zoom_potential (seed_test R) hM
  obtain ⟨δ₀,h₀,hs⟩ := h A (seed R) (Real.log M) (1/(4*L)) ha (seed_test R) hb (by positivity)
  refine ⟨δ₀,h₀,fun δ hδ => ?_⟩
  obtain ⟨ht,p,hp,hu⟩ := hs δ hδ
  refine ⟨ht,p,hp,?_⟩
  intro Ω m P hP μ X hm sol
  refine (hu hm.2 sol).trans (measureReal_mono ?_)
  rintro ω ⟨hω,hb'⟩
  rw [plateau_pair hM hc] at hω
  rw [Real.exp_log (zero_lt_one.trans_le hM)] at hb'
  exact ⟨amplify_pair hL hM (hR μ hm) hω,hb'⟩

end Unified.Local16.Control
