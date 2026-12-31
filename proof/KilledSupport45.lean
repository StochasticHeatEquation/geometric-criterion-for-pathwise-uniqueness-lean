import KilledDom45

/-! The support statements apply to the actual coefficients. Two
disjoint active sections give a pointwise zero product before any
stochastic integration or localization. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

variable {J I : ℝ≥0 → Ω → ℝ} {B : Calendar45} {H : Set (ℝ≥0 × ℝ)}
    {S : ℝ≥0} {d w : ℝ≥0 → Ω → ℝ → ℝ} {η : Law Ω} {Q : Noise45 Ω}

omit [IsProbabilityMeasure P] in
theorem At45.zero_outside (h : At45 P F R G T c u ξ X A t J)
    (q : ℝ≥0) (ω : Ω) (y : ℝ) (hy : (q,y) ∉ G ∨ q ∉ Ioc 0 t) :
    integrand45 t c u (A.weight t) q ω y = 0 := by
  rcases hy with h'|h'
  · exact h.support q ω y h'
  simp [integrand45,h']

omit [IsProbabilityMeasure P] in
theorem At45.disjoint (h : At45 P F R G T c u ξ X A t J)
    (g : At45 P F Q H S d w η Y B s I)
    (hd : ∀ q ∈ Ioc 0 (min s t), ∀ y, (q,y) ∈ G → (q,y) ∉ H)
    (q : ℝ≥0) (ω : Ω) (y : ℝ) :
    integrand45 t c u (A.weight t) q ω y * integrand45 s d w (B.weight s) q ω y = 0 := by
  by_cases hg : (q,y) ∈ G ∧ q ∈ Ioc 0 t
  · suffices e : (q,y) ∉ H ∨ q ∉ Ioc 0 s from mul_eq_zero.mpr (Or.inr (g.zero_outside _ _ _ e))
    exact or_iff_not_imp_right.mpr fun hn =>
      hd q ⟨hg.2.1,le_min (not_not.mp hn).2 hg.2.2⟩ y hg.1
  exact mul_eq_zero.mpr (Or.inl (h.zero_outside _ _ _ (not_and_or.mp hg)))

theorem At45.mark_zero (h : At45 P F (stable45 D) G T c u ξ X A t J)
    (z : Ω × Stable.Point) (hy : (z.2.1,z.2.2.1) ∉ G) :
    Local16.driver (fun ω q y => integrand45 t c u (A.weight t) q ω y) z = 0 := by
  simp [Local16.driver,h.support _ _ _ hy]

theorem At45.disjoint_marks (h : At45 P F (stable45 D) G T c u ξ X A t J)
    (g : At45 P F (stable45 D) H S d w η Y B s I)
    (hd : ∀ q ∈ Ioc 0 (min s t), ∀ y, (q,y) ∈ G → (q,y) ∉ H)
    (z : Ω × Stable.Point) :
    Local16.driver (fun ω q y => integrand45 t c u (A.weight t) q ω y) z *
      Local16.driver (fun ω q y => integrand45 s d w (B.weight s) q ω y) z = 0 := by
  rcases mul_eq_zero.mp (h.disjoint g hd z.2.1 z.1 z.2.2.1) with e|e <;>
    simp [Local16.driver,e]

end Unified.DotTakeover.L44
