import H12
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]
variable (D : PathData Ω) {a : ℝ} (ha : 0 < a) (A : Suite)
    (ρ : ℝ × Ω → ℝ → ℝ)
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (R b : ℝ)
local notation "vol₁₂" => boxVol μ D.T R a b

theorem space_along (hr : 0 ≤ R) (i : ℕ) (φ dx dxx : Test) (dH : Point Ω → ℝ)
    (iu : Integrable (xu P D ha A i dxx) vol₁₂)
    (iv : Integrable (xv P D ha A ρ i φ) vol₁₂)
    (der : ∀ᵐ y ∂(ST μ D.T).prod (cut a b),
      let f := fun x => φ y.1.1 x y.2
      let df := fun x => dx y.1.1 x y.2
      let ddf := fun x => dxx y.1.1 x y.2
      let g := fun x => valH P D ha A (y.1,x,y.2)
      let dg := fun x => dH (y.1,x,y.2)
      let ddg := fun x => xxH P D ha A ρ (y.1,x,y.2)
      (∀ x ∈ Icc (-R) R, HasDerivAt f (df x) x) ∧
      (∀ x ∈ Icc (-R) R, HasDerivAt df (ddf x) x) ∧
      (∀ x ∈ Icc (-R) R, HasDerivAt g (dg x) x) ∧
      (∀ x ∈ Icc (-R) R, HasDerivAt dg (ddg x) x) ∧
      IntervalIntegrable ddf volume (-R) R ∧ IntervalIntegrable ddg volume (-R) R ∧
      f (-R) = 0 ∧ f R = 0 ∧ df (-R) = 0 ∧ df R = 0) :
    Along (cx μ D.T R a b) (xu P D ha A i dxx) (xv P D ha A ρ i φ) := by
  refine ⟨iu,iv,?_⟩
  dsimp only [cx,space,cut]
  filter_upwards [der] with y hy
  obtain ⟨f,df,g,dg,j,k,z0,z1,z2,z3⟩ := hy
  have h : -R ≤ R := by linarith
  rw [← uIcc_of_le h] at f df g dg
  simp only [xu,xv,event,lift,atH]
  exact space_slice h (y.1.1 < stop D i y.1.2) (posH a y.2)
    (fun x => φ y.1.1 x y.2) (fun x => dx y.1.1 x y.2) (fun x => dxx y.1.1 x y.2)
    (fun x => valH P D ha A (y.1,x,y.2)) (fun x => dH (y.1,x,y.2))
    (fun x => xxH P D ha A ρ (y.1,x,y.2)) f df g dg j k z0 z1 z2 z3
#print axioms space_along
end Physical
end Gen.Par
