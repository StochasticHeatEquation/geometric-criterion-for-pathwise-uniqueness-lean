import MSGVisitPhysical

/- L30 on the translated open balls used by both fixed-grid error lists.
   The selected leading constant is independent of radius, time, height
   and center. No sequence or rate is constructed here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.OrdinaryVisit
open Local16
open Laplace30 Laplace30.Coarse
open VisitPair (Trial Near ShortInput ModifiedInput FirstWindow SecondWindow)
open Laplace30.Coarse.FirstVisit (LaplaceOrder)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w
variable {α γ H : ℝ}
set_option maxHeartbeats 1100000


def translated (r z : ℝ) : Set (ℝ → ℝ) :=
  {g | ∃ y : ℝ, |y| ≤ 2 ∧ g = windowTest (Metric.ball y r) z}

theorem translated_decay (r z : ℝ) : UniformDecay (translated r z) := by
  intro δ hδ
  refine ⟨r+2,?_⟩
  rintro g ⟨y,hy,rfl⟩ x hx
  have h : x ∉ Metric.ball y r := by
    rw [Metric.mem_ball,Real.dist_eq,not_lt]
    have a := abs_add_le (x-y) y
    rw [sub_add_cancel] at a
    linarith
  rw [windowTest,indicator_of_notMem h]
  exact hδ.le

theorem translated_payoff (y r z : ℝ) (μ : State) :
    payoff (windowTest (Metric.ball y r) z) μ =
      Real.exp (-(ManyLog.ball μ y r / z)) := by
  rw [payoff,window_obs measurableSet_ball,Real.ball_eq_Ioo]
  rfl

/-- L30's family theorem and the actual Laplace order. This estimate does
not presuppose that the normalized errors along a chosen sequence vanish. -/
theorem short_balls (ok : RootAux.Admissible α γ) :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{w} α γ L := by
  obtain ⟨K,hK,h⟩ := short_ordinary_paths.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩
  refine ⟨K,hK,?_⟩
  intro v r z hv _ hz ε hε
  have ht := Real.toNNReal_pos.mpr hv
  have hS : ∀ g ∈ translated r z, Laplace30.Test g (1/z) := by
    rintro g ⟨_,_,rfl⟩
    exact window_test measurableSet_ball hz
  obtain ⟨ξ₀,R,hξ,hR,run⟩ := h v.toNNReal ht (translated r z)
    (1/z) hS (translated_decay r z) ε hε
  refine ⟨ξ₀,R,hξ,hR,?_⟩
  intro o near y hy
  have e := run o.coef near.2.1 near.2.2 o.Ω o.P o.F o.input
    (windowTest (Metric.ball y r) z) ⟨y,hy,rfl⟩ o.base o.inc o.X o.Y o.x o.y o.upper o.lower
  have b := e.2 fun _ _ law =>
    compact_product (FirstVisit.actual_laplace_order ok) ht law _ _
  simp only [translated_payoff,Real.coe_toNNReal _ hv.le,mass_eq] at b
  exact b

end Unified.ManySamples.OrdinaryVisit
