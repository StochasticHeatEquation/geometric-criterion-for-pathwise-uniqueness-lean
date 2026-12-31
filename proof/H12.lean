import Factors12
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

theorem scale_along (hab : a ≤ b) (i : ℕ) (σ : ℝ) (φ dh : Test)
    (iu : Integrable (hu P D ha A i σ φ dh) vol₁₂)
    (iv : Integrable (hv P D ha A ρ i σ φ) vol₁₂)
    (der : ∀ᵐ y ∂(ST μ D.T).prod (space R),
      let f := φ y.1.1 y.2
      let df := dh y.1.1 y.2
      let g := fun r => valPsi P D ha A (y.1,y.2,r)
      let dg := fun r => hPsi P D ha A ρ (y.1,y.2,r)
      (∀ r ∈ Icc a b, HasDerivAt f (df r) r) ∧
      (∀ r ∈ Icc a b, HasDerivAt g (dg r) r) ∧
      IntervalIntegrable df volume a b ∧ IntervalIntegrable dg volume a b ∧
      f a = 0 ∧ f b = 0) :
    Along (ch μ D.T R a b) (hu P D ha A i σ φ dh) (hv P D ha A ρ i σ φ) := by
  refine ⟨iu,iv,?_⟩
  dsimp only [ch,cut]
  filter_upwards [der] with y hy
  obtain ⟨f,g,df,dg,z0,z1⟩ := hy
  rw [← uIcc_of_le hab] at f g
  have s := scale_slice hab (y.1.1 < stop D i y.1.2) σ (φ y.1.1 y.2) (dh y.1.1 y.2)
    (fun r => valPsi P D ha A (y.1,y.2,r)) (fun r => hPsi P D ha A ρ (y.1,y.2,r))
    f g df dg z0 z1
  refine Eq.trans ?_ (s.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))] with r hr
    rw [hu,event]
    simp only [lift,atH,posH,if_pos (ha.trans hr.1)]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))] with r hr
    rw [hv,event]
    simp only [lift,atH,posH,if_pos (ha.trans hr.1)]
#print axioms scale_along
end Physical
end Gen.Par
