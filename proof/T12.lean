import X12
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

theorem time_along (i : ℕ) (φ ds : Test)
    (iu : Integrable (tu P D ha A i ds) vol₁₂)
    (iv : Integrable (tv P D ha A ρ i φ) vol₁₂)
    (mean : ∀ᵐ y ∂(space R).prod (cut a b),
      let f := fun t => φ t y.1 y.2
      let df := fun t => ds t y.1 y.2
      let F := rawTest P D ha A y.1 y.2
      let G := fun t o => generator P D ha A ρ ((t,o),y)
      (∀ t ∈ Icc 0 D.T, HasDerivAt f (df t) t) ∧ f 0 = 0 ∧ f D.T = 0 ∧
      Integrable df (clockVol D.T) ∧
      Integrable (Function.uncurry (gate (stop D i) G)) (ST μ D.T) ∧
      ∀ t ∈ Ioc 0 D.T, (∫ o, F (min t (stop D i o)) o ∂μ) - (∫ o, F 0 o ∂μ) =
        ∫ o, (∫ s in Ioc 0 (min t (stop D i o)), G s o) ∂μ) :
    Along (ct μ D.T R a b) (tu P D ha A i ds) (tv P D ha A ρ i φ) := by
  refine ⟨iu,iv,?_⟩
  dsimp only [ct,ST]
  filter_upwards [mean,iu.prod_left_ae,iv.prod_left_ae] with y hy u v
  obtain ⟨d,z0,z1,j,k,e⟩ := hy
  refine (integral_prod _ u).trans (Eq.trans ?_ (integral_prod _ v).symm)
  rcases y with ⟨x,h⟩
  simp only [tu_eq,tv_eq]
  exact time_slice μ D.hT (posH a h) (stop D i)
    (fun t => φ t x h) (fun t => ds t x h)
    (rawTest P D ha A x h)
    (fun t o => generator P D ha A ρ ((t,o),x,h)) d z0 z1 j k e
#print axioms time_along
end Physical
end Gen.Par
