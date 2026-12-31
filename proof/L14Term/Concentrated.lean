import L14Term.Near
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal
namespace SHEUnified.L14Term
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ : ℝ} {μ ν : FM}
    {x u : ℕ → ProbabilityMeasure FM} {X U : ProbabilityMeasure FM} {q : ℕ → Coupling}


local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000


def concentrated (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ x y : FM,
    x ≠ 0 → y ≠ 0 → mom y 4 < 1 → mom y 4 < r → mom y 4 ^ (1/4:ℝ) < mom x 4 →
    c < mom x 4 → a^2/2 * mom y 4 < mom y 2 →
    ∃ᶠ n in atTop, ∃ p, Connects (finite i hg (x+y) n) (finite i hg x n) p ∧
      p.toMeasure.real {z | a * mom y 4 < mom z.1 1 - mom z.2 1} ≤ a

theorem reduction (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hard : concentrated i hg) :
    diagonal i hg 1 := by
  intro a ha
  obtain ⟨c,hc,near⟩ := near_zero hg ha
  obtain ⟨r,hr,bound⟩ := hard a c ha hc
  refine ⟨min r c,lt_min hr hc,?_⟩
  intro x y nx ny y1 yr yl
  by_cases hf : mom y 2 ≤ a^2/2 * mom y 4
  · exact (finite_far (ν:=x) hg ny ha hf).frequently
  by_cases ht : c < mom x 4
  · exact bound x y nx ny y1 (yr.trans_le (min_le_left ..)) yl ht (lt_of_not_ge hf)
  have le : x.toMeasure ≤ (x+y).toMeasure :=
    fun s => show x.toMeasure s ≤ x.toMeasure s + y.toMeasure s from le_self_add
  choose q links using finite_ordered hg le
  have b := near x y ny (le_of_not_gt ht) (yr.le.trans (min_le_right ..))
  have closed : IsClosed (trigger a y) :=
    isClosed_le continuous_const (heat_gap_cont zero_lt_one)
  have e := upper_on_closed (finite_tendsto hg (x+y)) (finite_tendsto hg x)
    links closed (half_pos ha).le b (half_pos ha)
  apply Eventually.frequently
  filter_upwards [e] with n hn
  rw [add_halves] at hn
  exact ⟨q n,links n,(measureReal_mono (μ:=(q n).toMeasure)
    (show {z : FM × FM | a * mom y 4 < mom z.1 1 - mom z.2 1} ⊆ trigger a y from
      fun z h => (show a * mom y 4 < mom z.1 1 - mom z.2 1 from h).le)).trans hn⟩

theorem cost_from_concentrated (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hard : concentrated i hg) :
    relativePrice (orderedKernel.{0} i hg) 1 :=
  price_from_finite hg zero_lt_one (reduction hg hard)

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.reduction
#print axioms SHEUnified.L14Term.cost_from_concentrated
