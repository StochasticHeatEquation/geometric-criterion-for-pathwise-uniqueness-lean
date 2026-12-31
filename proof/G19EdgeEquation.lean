import G19NullDrivers
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}


open Unified.Local17.Physical
variable {Z : Paths.Process Ω} {z : Paths.Field Ω}

theorem integral_identical (B : WhiteNoise P F) {G H : Scalar Ω}
    (e : G = H) (pg : PredictableField F G) (ph : PredictableField F H)
    (lg : LocallySquareIntegrable P G) :
    ∃ lh : LocallySquareIntegrable P H, localIntegral B pg lg = localIntegral B ph lh := by
  subst H
  exact ⟨lg,rfl⟩

theorem white_edge_increment {W B : WhiteNoise P F}
    (hu : Gaussian.WeakSolution W γ μ U u) (hz : Gaussian.WeakSolution B γ δ Z z)
    (he : u = 0 ∨ z = 0) :
    ∃ pg : Paths.PredictableField F.predictable (source 2 γ u z),
      ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z (source 2 γ u z) pg f hf := by
  have pg := (local_source (by norm_num : (1:ℝ)<2) le_rfl hu.admissible.1 hu.admissible.2
    (raw_inputs (by norm_num) le_rfl hu.admissible.1 hu.admissible.2 hu.paths.predictable
      (white_local_full hu)) hz.paths.predictable (white_local_full hz)).predictable
  refine ⟨pg,?_⟩
  intro f hf
  obtain ⟨intg,l,h⟩ := hz.equation f hf
  let g := fun p : ℝ≥0 × ℝ => f p.2
  have eg : Gaussian.integrand γ z g = Gaussian.integrand 1 (source 2 γ u z) g := by
    funext t w x
    simp only [Gaussian.integrand,Real.rpow_one,
      edge_coefficient (by norm_num : (0:ℝ)<2) hu.admissible.1 he]
  have mg : Measurable g := hf.1.continuous.measurable.comp measurable_snd
  obtain ⟨l',e⟩ := integral_identical B eg
    (Gaussian.predictable_integrand hz.paths.predictable γ mg)
    (Gaussian.predictable_integrand pg 1 mg) l
  refine ⟨intg,l',?_⟩
  rw [←e]
  exact h

theorem marked_edge_increment {B : MarkedPRM a P F}
    (hz : LocalWeakSolution B γ δ Z z) (he : u = 0 ∨ z = 0) :
    ∀ f, Gaussian.IsTest f → LocalIdentity B 1 δ Z (source a.val γ u z) f := by
  intro f hf
  obtain ⟨intg,I,h,h'⟩ := hz.equation f hf
  have e : (fun p : Ω × Point => markField 1 (source a.val γ u z) f p.1 p.2) =
      (fun p : Ω × Point => markField γ z f p.1 p.2) := by
    funext p
    simp only [markField,Real.rpow_one,edge_coefficient (zero_lt_one.trans a.property.1)
      hz.admissible.1 he]
  refine ⟨intg,I,?_,h'⟩
  rw [e]
  exact h

theorem white_edge_out {W B A : WhiteNoise P F} (p : whitePair W B)
    (hu : Gaussian.WeakSolution W γ μ U u) (hz : Gaussian.WeakSolution B γ δ Z z)
    (hx : Gaussian.WeakSolution A γ (μ+δ) (U+Z) (u+z)) (edge : u = 0 ∨ z = 0) :
    WhiteOutput W B A γ μ δ U Z u z := by
  have he : ∀ᵐ w ∂P, ∀ t, (U+Z) t w = U t w + Z t w := ae_of_all _ fun _ _ => rfl
  have x : orderedWeak none γ P F (μ+δ) (U+Z) := ⟨A,u+z,hx⟩
  have l : orderedWeak none γ P F μ U := ⟨W,u,hu⟩
  exact ⟨p,hu,hx,hz.paths,white_edge_increment hu hz edge,fun t w y =>
    coefficient_exact (by norm_num : (0:ℝ)<2) hu.admissible.1 (u t w y) (z t w y),
    white_gap_expected_root hx hu he hz.paths.predictable hz.paths.leftDensity,
    (original_difference_heat x l he).2⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.integral_identical
#print axioms SHEUnified.Group19.Triangle.integral_identical
#check @SHEUnified.Group19.Triangle.white_edge_increment
#print axioms SHEUnified.Group19.Triangle.white_edge_increment
#check @SHEUnified.Group19.Triangle.marked_edge_increment
#print axioms SHEUnified.Group19.Triangle.marked_edge_increment
#check @SHEUnified.Group19.Triangle.white_edge_out
#print axioms SHEUnified.Group19.Triangle.white_edge_out

