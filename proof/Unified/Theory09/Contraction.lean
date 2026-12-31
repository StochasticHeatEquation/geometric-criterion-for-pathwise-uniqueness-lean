import Unified.Theory09.Cross
import Unified.Theory09.Physical

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {K : ℝ → ℝ → ℝ} {Z : Ω → ℝ}

/-- Finite sums of products of the martingale parts in the weak equation.
Each pure term uses its own two physical tests and the same stop. -/
inductive Contraction (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : (ℝ → ℝ → ℝ) → (Ω → ℝ) → Prop
  | pure {f g : ℝ → ℝ} (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
      Contraction μ X σ t (fun y z => f y * g z) (fun ω =>
        stoppedProcess (residual μ X f) σ t ω * stoppedProcess (residual μ X g) σ t ω)
  | add {K L Z V} : Contraction μ X σ t K Z → Contraction μ X σ t L V →
      Contraction μ X σ t (fun y z => K y z + L y z) (fun ω => Z ω + V ω)

open scoped ContDiff in
omit m in
theorem SmoothSum.contract (hk : SmoothSum K) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (h k x : ℝ) :
    ∃ Z, Contraction μ X σ t (fun y z => weight h k x y * weight h k x z * K y z) Z := by
  induction hk with
  | pure f g hf hg kf kg =>
    have hw : ContDiff ℝ ∞ (weight h k x) := by
      have hu := MildKernel.smooth h x 0
      unfold MildKernel.φ at hu
      rw [sub_zero] at hu
      exact contDiff_const.mul hu
    have he : (fun y z => weight h k x y * weight h k x z * (f y * g z)) =
        (fun y z => (weight h k x y * f y) * (weight h k x z * g z)) := by
      funext y z
      ring
    rw [he]
    exact ⟨_,.pure ⟨hw.mul hf,kf.mul_left⟩ ⟨hw.mul hg,kg.mul_left⟩⟩
  | add _ _ ih ij =>
    obtain ⟨_,h₁⟩ := ih
    obtain ⟨_,h₂⟩ := ij
    simp only [mul_add]
    exact ⟨_,.add h₁ h₂⟩

variable [F.IsRightContinuous] [F.IsComplete P]

theorem contraction_mean (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hZ : Contraction μ X (shapeStop X u a (2*γ) n T t) t K Z) :
    let ν := (stopped P (shapeStop X u a (2*γ) n T t)).prod volume
    Integrable Z P ∧ Integrable (fun p => K p.2 p.2 * rate u (2*γ) p) ν ∧
    (∫ ω, Z ω ∂P) = 2 * ∫ p, K p.2 p.2 * rate u (2*γ) p ∂ν := by
  intro ν
  induction hZ with
  | @pure f g hf hg =>
    obtain ⟨A,hA⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
    obtain ⟨B,hB⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
    refine ⟨(test_centered S ha n T t hf).1.integrable_mul (test_centered S ha n T t hg).1,
      ?_,physical_cross S ha n T t hf hg⟩
    have hm : Measurable (fun p : (Ω × ℝ) × ℝ => f p.2 * g p.2) :=
      (hf.1.continuous.measurable.comp measurable_snd).mul
        (hg.1.continuous.measurable.comp measurable_snd)
    refine Integrable.congr ((shape_clock S.paths ha (2*γ) n T t).mul_bdd (c := A*B)
      hm.aestronglyMeasurable ?_) (.of_forall fun _ => mul_comm ..)
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))
  | @add K L Z V _ _ ih ij =>
    obtain ⟨hi,hk,he⟩ := ih
    obtain ⟨hj,hl,hv⟩ := ij
    simp only [add_mul]
    refine ⟨hi.add hj,hk.add hl,?_⟩
    rw [integral_add hi hj,integral_add hk hl,he,hv,mul_add]

end Unified.Theory09
