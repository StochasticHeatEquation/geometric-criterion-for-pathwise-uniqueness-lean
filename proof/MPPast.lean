import L13Common
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 600000
open SheTheorem

-- Commuting an integral with past measurability, without progressive data.
section Sections
variable {X Y : Type*} {m' : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {μ : Measure X}
    {f : X → Y → ℝ} {b : ℝ}

lemma swap_weight [IsFiniteMeasure μ] (mf : Measurable (Function.uncurry f))
    (bd : ∀ x y, ‖f x y‖ ≤ b) {g : X → ℝ} (ig : Integrable g μ) :
    (∫ x, (∫ y, f x y ∂ν) * g x ∂μ) = ∫ y, ∫ x, f x y * g x ∂μ ∂ν := by
  simp_rw [← integral_mul_const]
  exact integral_integral_swap (f:=fun x y => f x y * g x)
    ((ig.comp_fst ν).bdd_mul mf.aestronglyMeasurable (ae_of_all _ fun z => bd z.1 z.2))

lemma past_average_finite [IsFiniteMeasure μ] (le : m' ≤ m)
    (mf : Measurable (Function.uncurry f)) (bd : ∀ x y, ‖f x y‖ ≤ b)
    (hp : ∀ᵐ y ∂ν, Measurable[m'] (fun x => f x y)) :
    let a := fun x => ∫ y, f x y ∂ν
    a =ᵐ[μ] μ[a | m'] := by
  intro a
  have ia : Integrable a μ :=
    (Integrable.of_bound (μ:=μ.prod ν) mf.aestronglyMeasurable b
      (ae_of_all _ fun z => bd z.1 z.2)).integral_prod_left
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ia.integrableOn) (fun _ _ _ => integrable_condExp.integrableOn) ?_
  intro S ms _
  let g := S.indicator (fun _ => (1 : ℝ))
  have mg : Measurable g := measurable_const.indicator ms
  have bg : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [g,hx]
  have ig : Integrable g μ := Integrable.of_bound mg.aestronglyMeasurable 1 (ae_of_all _ bg)
  have bg' : ∀ᵐ x ∂μ, ‖μ[g | m'] x‖ ≤ 1 := by
    have hi := condExp_mono (m:=m') ig (integrable_const (1:ℝ))
      (ae_of_all _ fun x => (le_abs_self _).trans (bg x))
    have lo := condExp_mono (m:=m') (integrable_const (-1:ℝ)) ig
      (ae_of_all _ fun x => (abs_le.mp (bg x)).1)
    rw [condExp_const le] at hi lo
    filter_upwards [hi,lo] with x h l using abs_le.mpr ⟨l,h⟩
  have flip (u : X → ℝ) :
      (∫ x in S, u x ∂μ) = ∫ x, u x * g x ∂μ := by
    rw [← integral_indicator ms]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [g,hx]
  have adj : (∫ x, a x * μ[g | m'] x ∂μ) = ∫ x, μ[a | m'] x * g x ∂μ := by
    have x : Integrable (a * μ[g | m']) μ :=
      ia.mul_bdd integrable_condExp.aestronglyMeasurable bg'
    have y : Integrable (μ[a | m'] * g) μ :=
      integrable_condExp.mul_bdd mg.aestronglyMeasurable (ae_of_all _ bg)
    exact (integral_condExp (f:=a * μ[g | m']) le).symm.trans
      ((integral_congr_ae ((condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp x ia).trans
        (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp y ig).symm)).trans
        (integral_condExp le))
  rw [flip,flip,← adj]
  unfold a
  rw [swap_weight mf bd ig,swap_weight mf bd integrable_condExp]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  have h : Integrable ((fun x => f x y) * g) μ :=
    ig.bdd_mul ((hy.mono le le_rfl).aestronglyMeasurable) (ae_of_all _ fun x => bd x y)
  exact (integral_condExp (f:=(fun x => f x y) * g) le).symm.trans
    (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hy.stronglyMeasurable h ig))

theorem past_average [SFinite μ] (le : m' ≤ m)
    (mf : Measurable (Function.uncurry f)) (bd : ∀ x y, ‖f x y‖ ≤ b)
    (hp : ∀ᵐ y ∂ν, Measurable[m'] (fun x => f x y)) :
    ∃ g : X → ℝ, Measurable[m'] g ∧ ∀ᵐ x ∂μ, g x = ∫ y, f x y ∂ν := by
  obtain ⟨ρ,hρ,h,_⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  exact ⟨_,stronglyMeasurable_condExp.measurable,
    h.ae_le (past_average_finite (μ:=ρ) le mf bd hp).symm⟩

end Sections
