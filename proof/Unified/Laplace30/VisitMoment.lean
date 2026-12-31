import Unified.Laplace30.VisitOriginal
import Unified.Laplace30.VisitLarge

/-!
V8 modified-first-visit-increment-proof, 42166d6c.
No coarse upper bound is required here. A smooth subtest and the actual
first-moment estimate for its stochastic integral give the far endpoint
of the chord. The remaining input is convexity from laplace-order.
-/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local16.RootAux
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

universe u
set_option maxHeartbeats 300000
variable {α γ H C₂ : ℝ}

/-- The coefficient and terminal family are the same at both ends of the
chord. This form accepts R15 white_convex or near_convex at the actual test. -/
theorem first_visit_of_convexity (ok : Admissible α γ) (hH : 0 < H) (C₂ : ℝ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → StartConvex (value K (modified H ε)) →
      b * mass ν ≤ delta K (modified H ε) μ ν := by
  let L := exp (-(windowFactor H * (2*C₂)))
  have hL : 0 < L := exp_pos _
  obtain ⟨A,hA,large⟩ := large_start.{u} ok hL
  have ha := zero_lt_one.trans_le hA
  refine ⟨L / (2*A),by positivity,?_⟩
  intro r K hs μ ν hμ hν hz ε he cv
  rcases (mass_nonneg ν).eq_or_lt with h | h
  · rw [zero_mass K (modified H ε) μ ν h.symm,←h,mul_zero]
  obtain ⟨π₀,hp,hi,hm,eq⟩ := normalized_increment hν h
  have dec := cv.decreases (value_nn _ _) (fun η => by
    have ip := hs.prob η
    exact (modified_test hH he.1).value_le K η)
  have hlo : L ≤ value K (modified H ε) μ :=
    modified_floor hH he (hs.prob μ) (hs.mean zero_lt_one) hμ
  have hu : value K (modified H ε) (μ + A.toNNReal • π₀) ≤ L / 2 := by
    have le : (A.toNNReal • π₀ : State).toMeasure ≤ (μ + A.toNNReal • π₀).toMeasure := by
      rw [FiniteMeasure.toMeasure_add]
      exact Measure.le_add_left le_rfl
    exact (dec _ _ le).trans ((modified_upper hH he.1 (hs.prob _)).trans
      (large r K hs π₀ hp hi hm))
  have gap := increment_from_gap cv μ π₀ hA (show mass ν ∈ Icc (0:ℝ) 1 from ⟨h.le,hz⟩)
    hlo hu
  rw [eq] at gap
  exact gap

/-- All regularizations, both driving noises, and the full closed
perturbation interval. Only the original first conclusion of laplace-order
is used. No interval growth condition is needed in this stronger form. -/
theorem uniform_of_order (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (C₂ : ℝ) (order : LaplaceOrder.{u} α γ) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → b * mass ν ≤ delta K (modified H ε) μ ν := by
  have ok : Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  have hh : 0 < H := lt_of_lt_of_le (by norm_num) hH
  obtain ⟨b,hb,bound⟩ := first_visit_of_convexity.{u} ok hh C₂
  refine ⟨b,hb,?_⟩
  intro r K hs μ ν hμ hν hz ε he
  exact bound r K hs μ ν hμ hν hz ε he
    (convex_at_one order r K hs (modified_test hh he.1))

/-- The literal original statement with ε₀ = ξ₀ = R = 1 possible.
The three threshold choices are made before the regularization,
solution laws, starts, and perturbation. -/
theorem modified_first_visit_increment_of_order
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (_hC₂ : 0 ≤ C₂)
    (order : LaplaceOrder.{u} α γ) :
    ∃ ε₀ c ξ R : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < ξ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D →
      ∀ K : Terminal, SchemeTerminal.{u} r γ 1 K →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 ε₀ →
      ∀ f : ℝ → ℝ, f = (fun x => (Metric.ball (0:ℝ) 1).indicator
        (fun _ => (1:ℝ)) x + ε * heatKernel H x) →
      c * mass ν ≤ value K f μ - value K f (μ + ν) := by
  obtain ⟨b,hb,h⟩ := uniform_of_order ha hg hH C₂ order
  refine ⟨1,b,1,1,zero_lt_one,hb,zero_lt_one,zero_lt_one,?_⟩
  intro r _ _ K hs μ ν hμ hν hz ε he f hf
  have eq : f = modified H ε := by
    rw [hf]
    funext x
    simp only [modified,windowOne,windowTest,div_one]
  rw [eq]
  exact h r K hs μ ν hμ hν hz ε he

end Unified.Laplace30.Coarse.FirstVisit
