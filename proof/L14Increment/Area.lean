import L14Increment.Alignment
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
variable {N : ℕ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

theorem psi_integrable {g : Ω × Point → ℝ} (hw : SimpleWindow a F g)
    (hn : ∀ z, 0 ≤ g z) (ω : Ω) :
    Integrable (fun z => Laplace.psi (g (ω,z))) (intensity a) := by
  have m : Measurable Laplace.psi := by unfold Laplace.psi; fun_prop
  exact (Laplace.section_int hw ω).mono_nonneg
    (m.comp (hw.pred.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z => Band.psi_pos _) (ae_of_all _ fun z => Band.psi_le (hn _))

namespace Band
variable (J : Band a k α)

def charge (γ : ℝ) (x u : Paths.Field Ω) (g : Test) (t : ℝ≥0) (ω : Ω) :=
  ∫ s in Ioc 0 t, (∫ y, J.gapExponent (J.size γ g x ω s y) (J.size γ g u ω s y))
    ∂((volume : Measure ℝ).comap NNReal.toReal)

theorem diff_area {ω : Ω} (h : Limit.Admissible α γ)
    (hg : Mild.Good g) (hn : ∀ z, 0 ≤ g z) (ht : Limit.Within N g)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (e : Aligned γ N k α p x u ω) (t : ℝ≥0) :
    Laplace.area a (J.difference γ N p x u g) t ω = J.charge γ x u g t ω := by
  let G := J.difference γ N p x u g
  have hw : SimpleWindow a F G := (J.turn N p).diff_window
    (Limit.active_window _ _ h hg ht hx) (Limit.active_window _ _ h hg ht hu)
  have hi : IntegrableOn (fun z => Laplace.psi (G (ω,z))) (Laplace.before t) (intensity a) :=
    (psi_integrable hw (fun _ => le_max_right ..) ω).integrableOn
  have ht0 : Laplace.before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with q hq
    have hq0 : 0 < q.1 := lt_of_le_of_ne bot_le hq.symm
    simp [Laplace.before,hq0]
  unfold IntegrableOn at hi
  rw [Measure.restrict_congr_set ht0,intensity,← Measure.restrict_prod_eq_prod_univ] at hi
  rw [Laplace.area,Measure.restrict_congr_set ht0,intensity,← Measure.restrict_prod_eq_prod_univ]
  erw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with s hs
  rw [integral_prod _ hs]
  apply integral_congr_ae
  filter_upwards with y
  rw [gapExponent,measure,← integral_indicator J.layer.measurable]
  apply integral_congr_ae
  filter_upwards with z
  have r := J.align h hn ht e s y z
  change Laplace.psi (max (_ - _) 0) = _
  rw [max_eq_left r.2,r.1]
  by_cases m : z ∈ J.layer.S
  · rw [indicator_of_mem m,indicator_of_mem m]
    rfl
  simp [m,Laplace.psi]

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.psi_integrable
#print axioms SHEUnified.L14Increment.Band.diff_area
