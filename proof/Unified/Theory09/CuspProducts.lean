import Unified.Theory09.KernelPassage

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

def cuspHeat (h k x c l : ℝ) (φ : ℝ → ℝ) (η : ℝ) :=
  weightedKernel h k x (fun y z => smoothCusp l (dilate φ η) (Real.sqrt (c/h) * (y-z)))

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Fix η before sending the finite tensor index to infinity. All four
deterministic terms and the martingale contraction use the very same sequence. -/
theorem cusp_products (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) {h : ℝ} (hh : a ≤ h) (k x c : ℝ) {l : ℝ} (hl : 0 ≤ l)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    let σ := shapeStop X u a (2*γ) n T t
    let A := ∫ p, (weight h k x p.2)^2 * rate u (2*γ) p ∂(stopped P σ).prod volume
    let q := fun η => 2 * (smoothCusp l (dilate φ η) 0 * A)
    Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (2*A)) ∧
    ∀ η : ℝ, 0 < η →
      kernelFormula P μ X σ t (cuspHeat h k x c l φ η) (q η) ∧
      ∃ K : ℕ → ℝ → ℝ → ℝ, ∃ Z : ℕ → Ω → ℝ,
        let U := fun i => weightedKernel h k x (K i)
        (∀ i, SmoothSum (K i)) ∧ (∀ i y z, |K i y z| ≤ 1) ∧
        (∀ i, Contraction μ X σ t (U i) (Z i)) ∧
        (∀ i, tensorRule P μ X σ t u γ (U i)) ∧
        kernelLimits P μ X σ t U (cuspHeat h k x c l φ η) ∧
        Tendsto (fun i => ∫ ω, Z i ω ∂P) atTop (𝓝 (q η)) := by
  intro σ A q
  obtain ⟨hq,he⟩ := cusp_contractions S ha n T t hh k x c hl hc hk hn hi
  refine ⟨by simpa only [mul_zero] using hq,?_⟩
  intro η hη
  obtain ⟨K,Z,hK,hb,ht,hd,hZ,hq'⟩ := he η hη
  let U := fun i => weightedKernel h k x (K i)
  let G := fun r => smoothCusp l (dilate φ η) (Real.sqrt (c/h) * r)
  obtain ⟨h₁,h₂⟩ := scaled_slots h k x K G hd
  obtain ⟨_,hB⟩ := weighted_bound ha hh k x hb
  have h₃ : Tendsto (fun i => ∫ ω, Z i ω ∂P) atTop (𝓝 (q η)) := by
    simpa only [mul_zero] using hq'
  obtain ⟨hL,hR⟩ := kernel_passage S ha n T t U (cuspHeat h k x c l φ η) Z (q η)
    hB (fun y z => (ht y z).const_mul _) h₁ h₂ hZ h₃
  exact ⟨hR,K,Z,hK,hb,hZ,fun i => gaussian_tensor S ha n T t (hZ i),hL,h₃⟩

end Unified.Theory09
