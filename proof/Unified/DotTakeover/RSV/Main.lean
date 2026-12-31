import Unified.DotTakeover.RSV.Tests

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Unified.DotTakeover.RSV

open Unified.Theory08
open Unified.BetaInversion (betaKernel betaKernel_integrable betaKernel_nonneg)

set_option maxHeartbeats 800000

/-- Absolute convergence for every t, regularity on the relative half-line,
outer integrability and the value, all on the same n and μ. -/
structure Computes (α : ℝ) (μ : Measure ℝ) (F : Test) (z : ℝ)
    (n : Measure ℝ) (v : ℝ) : Prop where
  domain : ∀ t, Domain α (relative F z n t)
  outer : Integrable (fun t => A α (relative F z n t)) μ
  value : N α μ F z n = v

variable {α z v : ℝ} {n μ : Measure ℝ} [IsFiniteMeasure μ] {F : Test}

theorem computes_const (hd : ∀ t, Domain α (relative F z n t)) (a : ℝ)
    (he : ∀ t, A α (relative F z n t) = a) (hv : μ.real univ * a = v) :
    Computes α μ F z n v := by
  refine ⟨hd, ?_, ?_⟩
  · simp_rw [he]
    exact integrable_const a
  · unfold N
    simp_rw [he]
    rw [integral_const, smul_eq_mul, hv]

theorem computes_affine (hd : ∀ t, Domain α (relative F z n t))
    {q : ℝ → ℝ} (hq : Integrable q μ) (a b : ℝ)
    (he : ∀ t, A α (relative F z n t) = a + b*q t)
    (hv : μ.real univ * a + b*(∫ t, q t ∂μ) = v) :
    Computes α μ F z n v := by
  refine ⟨hd, ?_, ?_⟩
  · simp_rw [he]
    exact (integrable_const a).add (hq.const_mul b)
  · unfold N
    simp_rw [he]
    rw [integral_add (integrable_const _) (hq.const_mul _),
      integral_const, integral_const_mul, smul_eq_mul, hv]

theorem four_tests
    (α : ℝ) (hα : 1 < α) (h₂ : α ≤ 2) (z : ℝ) (hz : 0 < z)
    (n : Measure ℝ) [IsProbabilityMeasure n] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (hk : BorelTests g K)
    (B : ℝ → ℝ) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    let p := α-1
    let D := T₀ p B
    let r := μ.real univ
    let G := ∫ t, g t ∂n
    let C := CK K n
    let H := ∫ t, g t ∂μ
    let V := ∫ t, fK K n t ∂μ
    Computes α μ (mass B) z n (r * (delta (delta D) z + delta D z)) ∧
    Computes α μ (linearTest B g) z n
      (r*G*(delta (delta D) z - p*delta D z) + α*H*delta D z) ∧
    Computes α μ (pairTest B K) z n
      (r*C*(α*p*D z - (α+p)*delta D z + delta (delta D) z)
        - 2*α*V*(p*D z - delta D z) + α*p*r*D z) ∧
    Computes α μ (primitive B) z n (r * delta D z) := by
  intro p D r G C H V
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine computes_const
      (fun t => domain_profile hα (mass_profile hz t) hz hb hl)
      (delta (delta D) z + delta D z) ?_ rfl
    intro t
    rw [A_profile hα h₂ (mass_profile hz t) hz hb hl]
    dsimp only [D, p]
    ring
  · refine computes_affine
      (fun t => domain_profile hα (hk.linear_profile n hz t) hz hb hl)
      (hk.g_int μ) (G * (delta (delta D) z - p*delta D z)) (α*delta D z) ?_ ?_
    · intro t
      rw [A_profile hα h₂ (hk.linear_profile n hz t) hz hb hl]
      dsimp only [D, p, G]
      ring
    · dsimp only [r, H]
      ring
  · refine computes_affine
      (fun t => domain_profile hα (hk.pair_profile n hz t) hz hb hl)
      (hk.f_int n μ)
      (C*(α*p*D z - (α+p)*delta D z + delta (delta D) z) + α*p*D z)
      (-2*α*(p*D z - delta D z)) ?_ ?_
    · intro t
      rw [A_profile hα h₂ (hk.pair_profile n hz t) hz hb hl]
      dsimp only [D, p, C]
      ring
    · dsimp only [r, V]
      ring
  · exact computes_const (domain_primitive hα hz hb hl n)
      (delta D z) (A_primitive hα h₂ hz hb hl n) rfl

/-- V8 relative-shape-variation-proof. The quadratic operator
(α - δ)(p - δ) is written out as αp - (α+p)δ + δ². -/
theorem relative_shape_variation
    (α : ℝ) (hα : 1 < α) (h₂ : α ≤ 2) (z : ℝ) (hz : 0 < z)
    (n : Measure ℝ) [IsProbabilityMeasure n] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (hk : BorelTests g K)
    (B : ℝ → ℝ) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    let p := α-1
    let D := T₀ p B
    let r := μ.real univ
    let G := ∫ t, g t ∂n
    let C := CK K n
    let H := ∫ t, g t ∂μ
    let V := ∫ t, fK K n t ∂μ
    N α μ (mass B) z n = r * (delta (delta D) z + delta D z) ∧
    N α μ (linearTest B g) z n =
      r*G*(delta (delta D) z - p*delta D z) + α*H*delta D z ∧
    N α μ (pairTest B K) z n =
      r*C*(α*p*D z - (α+p)*delta D z + delta (delta D) z)
        - 2*α*V*(p*D z - delta D z) + α*p*r*D z ∧
    N α μ (primitive B) z n = r * delta D z := by
  obtain ⟨hm,hg,hc,hp⟩ := four_tests α hα h₂ z hz n μ g K hk B hb hl
  exact ⟨hm.value, hg.value, hc.value, hp.value⟩

/-- Direct adapter for callers using the original fixed functions and tests. -/
theorem paper_rows (α : ℝ) (hα : 1 < α) (h₂ : α ≤ 2) (z : ℝ) (hz : 0 < z)
    (n : Measure ℝ) [IsProbabilityMeasure n] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (B : ℝ → ℝ) (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hl : LogBounds B) :
    let p := α-1
    let D := T₀ p B
    let r := μ.real univ
    Computes α μ (mass B) z n (r * (delta (delta D) z + delta D z)) ∧
    Computes α μ (single B) z n
      (r*G n*(delta (delta D) z - p*delta D z) + α*G μ*delta D z) ∧
    Computes α μ (pair B) z n
      (r*C n*(α*p*D z - (α+p)*delta D z + delta (delta D) z)
        - 2*α*(∫ t, f n t ∂μ)*(p*D z - delta D z) + α*p*r*D z) ∧
    Computes α μ (primitive B) z n (r * delta D z) :=
  four_tests α hα h₂ z hz n μ g K paper_tests B hb hl

end Unified.DotTakeover.RSV
