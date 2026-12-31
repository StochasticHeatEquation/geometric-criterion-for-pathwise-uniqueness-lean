import Unified.Theory09.ProductLimit
import Unified.Theory09.TensorNoise

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K L : ℝ → ℝ → ℝ} {Z : Ω → ℝ} {t : ℝ≥0}

def squarePair (K : ℝ → ℝ → ℝ) (ν : FiniteMeasure ℝ) :=
  ∫ p, K p.1 p.2 ∂(ν : Measure ℝ).prod (ν : Measure ℝ)

def slot (K : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (deriv (fun z => K z y)) x

omit m in
theorem Contraction.smooth (h : Contraction μ X σ t K Z) : SmoothSum K := by
  induction h with
  | pure hf hg => exact .pure _ _ hf.1 hg.1 hf.2 hg.2
  | add _ _ i j => exact .add i j

theorem SmoothSum.swap (h : SmoothSum K) : SmoothSum (fun x y => K y x) := by
  induction h with
  | pure f g hf hg kf kg =>
    simpa only [mul_comm] using SmoothSum.pure g f hg hf kg kf
  | add _ _ i j => exact .add i j

open scoped ContDiff in
theorem SmoothSum.slice (h : SmoothSum K) (y : ℝ) : ContDiff ℝ ∞ (fun x => K x y) := by
  induction h with
  | pure f g hf hg _ _ => exact hf.mul contDiff_const
  | add _ _ i j => exact i.add j

theorem slot_add (h : SmoothSum K) (k : SmoothSum L) :
    slot (fun x y => K x y + L x y) = fun x y => slot K x y + slot L x y := by
  funext x y
  have h₁ := h.slice y
  have h₂ := k.slice y
  have he : deriv (fun x => K x y + L x y) =
      fun x => deriv (fun z => K z y) x + deriv (fun z => L z y) x :=
    funext fun z => deriv_fun_add (h₁.differentiable (by simp) z)
      (h₂.differentiable (by simp) z)
  unfold slot
  rw [he]
  exact deriv_fun_add ((contDiff_infty_iff_deriv.mp h₁).2.differentiable (by simp) x)
    ((contDiff_infty_iff_deriv.mp h₂).2.differentiable (by simp) x)

theorem slot_pure (f g : ℝ → ℝ) :
    slot (fun x y => f x * g y) = fun x y => deriv (deriv f) x * g y := by
  funext x y
  simp only [slot,deriv_mul_const_field']

theorem SmoothSum.slot_smooth (h : SmoothSum K) : SmoothSum (slot K) := by
  induction h with
  | pure f g hf hg kf kg =>
    rw [slot_pure]
    have hd := second_test (f := f) ⟨hf,kf⟩
    exact .pure _ _ hd.1 hg hd.2 kg
  | add h k i j =>
    rw [slot_add h k]
    exact .add i j

theorem SmoothSum.square_integrable (h : SmoothSum K) (ν : FiniteMeasure ℝ) :
    Integrable (fun p => K p.1 p.2) ((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
  induction h with
  | pure f g hf hg kf kg =>
    exact (hf.continuous.integrable_of_hasCompactSupport kf).mul_prod
      (hg.continuous.integrable_of_hasCompactSupport kg)
  | add _ _ i j => exact i.add j

theorem square_add (h : SmoothSum K) (k : SmoothSum L) (ν : FiniteMeasure ℝ) :
    squarePair (fun x y => K x y + L x y) ν = squarePair K ν + squarePair L ν :=
  integral_add (h.square_integrable ν) (k.square_integrable ν)

theorem square_pure (f g : ℝ → ℝ) (ν : FiniteMeasure ℝ) :
    squarePair (fun x y => f x * g y) ν = Gaussian.pair ν f * Gaussian.pair ν g :=
  integral_prod_mul _ _

end Unified.Theory09
