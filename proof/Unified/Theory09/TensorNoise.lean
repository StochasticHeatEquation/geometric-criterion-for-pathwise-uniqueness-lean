import Unified.Theory09.Contraction

open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ h : ℝ} [F.IsRightContinuous] [F.IsComplete P]

theorem contraction_limit (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hh : a ≤ h) (k x : ℝ)
    (K : ℕ → ℝ → ℝ → ℝ) (Z : ℕ → Ω → ℝ) (r : ℝ)
    (hb : ∀ i y, |K i y y| ≤ 1) (ht : ∀ y, Tendsto (fun i => K i y y) atTop (𝓝 r)) :
    let w := weight h k x
    let σ := shapeStop X u a (2*γ) n T t
    (∀ i, Contraction μ X σ t (fun y z => w y * w z * K i y z) (Z i)) →
    Tendsto (fun i => ∫ ω, Z i ω ∂P) atTop
      (𝓝 (2 * (r * ∫ p, (w p.2)^2 * rate u (2*γ) p ∂(stopped P σ).prod volume))) := by
  intro w σ hZ
  let ν := (stopped P σ).prod (volume : Measure ℝ)
  have he (i) := contraction_mean S ha n T t (hZ i)
  obtain ⟨_,B,_,_,hw⟩ := weight_window ha hh |x| k
  let G := fun i (p : (Ω × ℝ) × ℝ) => w p.2 * w p.2 * K i p.2 p.2 * rate u (2*γ) p
  have hv : Tendsto (fun i => ∫ p, G i p ∂ν) atTop
      (𝓝 (∫ p, r * (w p.2 ^ 2 * rate u (2*γ) p) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => B^2 * rate u (2*γ) p)
      (fun i => (he i).2.1.aestronglyMeasurable)
      ((shape_clock S.paths ha (2*γ) n T t).const_mul _) ?_ ?_
    · intro i
      filter_upwards with p
      have hw' : |w p.2| ≤ B := by
        rw [abs_of_nonneg (weight_nonneg (ha.trans_le hh) k x _)]
        exact (hw h ⟨hh,le_rfl⟩ x le_rfl _).2
      unfold G
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rate_nonneg _ _ _),abs_mul,abs_mul,← sq]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg _) (hb i _)).trans
        (pow_le_pow_left₀ (abs_nonneg _) hw' 2)) (rate_nonneg _ _ _)
    · filter_upwards with p
      unfold G
      rw [show r * (w p.2 ^ 2 * rate u (2*γ) p) =
        w p.2 * w p.2 * r * rate u (2*γ) p by ring]
      exact ((ht p.2).const_mul _).mul_const _
  rw [integral_const_mul] at hv
  exact (hv.const_mul 2).congr' (.of_forall fun i => (he i).2.2.symm)

/-- Both limits of the Gaussian noise contraction for the cusp kernel.
The finite tensors retain the weighted second derivative limits, so this
uses the same approximations as the heat part. -/
theorem cusp_contractions (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hh : a ≤ h) (k x c : ℝ) {l : ℝ} (hl : 0 ≤ l)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) :
    let σ := shapeStop X u a (2*γ) n T t
    let w := weight h k x
    let v := MildKernel.φ h x 0
    let A := ∫ p, (w p.2)^2 * rate u (2*γ) p ∂(stopped P σ).prod volume
    let G := fun η r => smoothCusp l (dilate φ η) (Real.sqrt (c/h) * r)
    Tendsto (fun η => 2 * (G η 0 * A)) (𝓝[>] (0:ℝ)) (𝓝 (2*A)) ∧
    ∀ η : ℝ, 0 < η → ∃ K : ℕ → ℝ → ℝ → ℝ, ∃ Z : ℕ → Ω → ℝ,
      (∀ i, SmoothSum (K i)) ∧ (∀ i y z, |K i y z| ≤ 1) ∧
      (∀ y z, Tendsto (fun i => K i y z) atTop (𝓝 (G η (y-z)))) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → TendstoUniformly (fun i (p : ℝ × ℝ) =>
        deriv (deriv (fun y => v y * v p.2 *
          (if s = 1 then K i y p.2 else K i p.2 y))) p.1)
        (fun p => d2 v (fun _ => 1) (G η) s 1 p.1 p.2) atTop) ∧
      (∀ i, Contraction μ X σ t (fun y z => w y * w z * K i y z) (Z i)) ∧
      Tendsto (fun i => ∫ ω, Z i ω ∂P) atTop (𝓝 (2 * (G η 0 * A))) := by
  intro σ w v A G
  constructor
  · simpa [G] using ((smooth_limit hc hk hn hi hl 0).mul_const A).const_mul 2
  intro η hη
  obtain ⟨hd,hk',hp,h1⟩ := dilate_data hc hk hn hi hη
  obtain ⟨K,hK,hb,ht,hder⟩ := physical_tensors (ha.trans_le hh) x (Real.sqrt (c/h)) hl hd hk' hp h1
  choose Z hZ using fun i => (hK i).contract μ X σ t h k x
  refine ⟨K,Z,hK,hb,ht,hder,hZ,contraction_limit S ha n T t hh k x K Z (G η 0)
    (fun i y => hb i y y) ?_ hZ⟩
  intro y
  simpa [G] using ht y y

end Unified.Theory09
