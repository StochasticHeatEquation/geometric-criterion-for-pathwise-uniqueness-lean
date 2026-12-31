import Unified.Hit27.HitGrid27
import ShortB106V8
import Unified.Local16.RegBoundsActual
import Unified.Local18.BorelMean
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/- All events of the ambient filtration are used in the product formula.
   The measure on the terminal state is the marginal of the actual reader. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Hit27
open Laplace30 Local16 Local16.ShortV8

variable {Ω E : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → E} {ρ : Measure E} [IsProbabilityMeasure ρ]
    {Y : State × E → State} {f : ℝ → ℝ} {L : ℝ}

def marginal (ρ : Measure E) (Y : State × E → State) : Terminal :=
  fun μ => ρ.map (fun z => Y (μ,z))

theorem marginal_prob (hY : Measurable Y) (μ : State) :
    IsProbabilityMeasure (marginal ρ Y μ) := by
  have hm : Measurable (fun z => Y (μ,z)) := hY.comp measurable_prodMk_left
  refine ⟨?_⟩
  rw [marginal,Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]

theorem reader_value (hY : Measurable Y) (hf : Test f L) (μ : State) :
    value (marginal ρ Y) f μ = ∫ z, payoff f (Y (μ,z)) ∂ρ := by
  have hm : Measurable (fun z => Y (μ,z)) := hY.comp measurable_prodMk_left
  exact integral_map_of_stronglyMeasurable hm
    (show StronglyMeasurable (payoff f) from hf.obs_meas.neg.exp.stronglyMeasurable)

theorem marginal_map (hY : Measurable Y) (hN : MeasurePreserving N P ρ) (μ : State) :
    P.map (fun w => Y (μ,N w)) = marginal ρ Y μ := by
  have hm : Measurable (fun z => Y (μ,z)) := hY.comp measurable_prodMk_left
  rw [marginal,← hN.map_eq,Measure.map_map hm hN.measurable] <;> rfl

theorem payoff_integrable {A : Ω → State} (hA : Measurable A) (hf : Test f L) :
    Integrable (fun w => payoff f (A w)) P := by
  refine .of_bound ((hf.obs_meas.comp hA).neg.exp).aestronglyMeasurable 1 ?_
  filter_upwards with w
  rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
  exact hf.payoff_le _

theorem marginal_decreases (hY : Measurable Y) (hN : MeasurePreserving N P ρ)
    (ho : ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure → ∀ᵐ w ∂P,
      (Y (μ,N w)).toMeasure ≤ (Y (ν,N w)).toMeasure)
    (hf : Test f L) : Decreases (value (marginal ρ Y) f) := by
  have hm (μ : State) : Measurable (fun w => Y (μ,N w)) :=
    hY.comp (measurable_const.prodMk hN.measurable)
  have he (μ : State) :
      value (marginal ρ Y) f μ = ∫ w, payoff f (Y (μ,N w)) ∂P := by
    rw [value,← marginal_map hY hN]
    exact integral_map_of_stronglyMeasurable (hm μ)
      (show StronglyMeasurable (payoff f) from hf.obs_meas.neg.exp.stronglyMeasurable)
  intro μ ν h
  rw [he,he]
  apply integral_mono_ae (payoff_integrable (hm ν) hf) (payoff_integrable (hm μ) hf)
  filter_upwards [ho μ ν h] with w hw
  exact exp_le_exp.mpr (neg_le_neg (integral_mono_measure hw (ae_of_all _ hf.nonneg)
    (hf.int (Y (ν,N w)))))

theorem reader_restart (hG : G ≤ m) {ξ X : Ω → State} (hξ : Measurable[G] ξ)
    (hX : Measurable[m] X) (hn : Measurable[m] N) (hl : FutureLaw P G N ρ)
    (hY : Measurable Y) (he : X =ᵐ[P] fun w => Y (ξ w,N w)) (hf : Test f L) :
    P[(fun w => payoff f (X w)) | G] =ᵐ[P] fun w => value (marginal ρ Y) f (ξ w) := by
  let H := fun p => payoff f (Y p)
  let g := fun μ => ∫ z, H (μ,z) ∂ρ
  have HH : StronglyMeasurable H := (hf.obs_meas.comp hY).neg.exp.stronglyMeasurable
  have mg : StronglyMeasurable g := HH.integral_prod_right'
  have hg (μ) : g μ = value (marginal ρ Y) f μ := (reader_value hY hf μ).symm
  have hm : Measurable[G] (fun w => g (ξ w)) := mg.measurable.comp hξ
  have hi : Integrable (fun w => g (ξ w)) P := by
    refine .of_bound (hm.mono hG le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards with w
    letI := marginal_prob (ρ:=ρ) hY (ξ w)
    rw [hg,Real.norm_of_nonneg (value_nn _ _ _)]
    exact hf.value_le _ _
  have hx := hξ.mono hG le_rfl
  have hpay : (fun w => payoff f (X w)) =ᵐ[P] fun w => H (ξ w,N w) := by
    filter_upwards [he] with w hw
    rw [hw]
  have hu : (fun w => g (ξ w)) =ᵐ[P] P[(fun w => payoff f (X w)) | G] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG (payoff_integrable hX hf)
      (fun _ _ _ => hi.integrableOn) ?_ hm.aestronglyMeasurable
    intro A ha _
    have hI : Integrable H (((P.restrict A).map ξ).prod ρ) := by
      refine .of_bound HH.aestronglyMeasurable 1 ?_
      filter_upwards with p
      change ‖payoff f (Y p)‖ ≤ 1
      rw [payoff,Real.norm_of_nonneg (exp_pos _).le]
      exact hf.payoff_le _
    rw [integral_congr_ae (ae_restrict_of_ae hpay)]
    change (∫ w, g (ξ w) ∂P.restrict A) =
      ∫ w, H ((fun z => (ξ z,N z)) w) ∂P.restrict A
    rw [← integral_map_of_stronglyMeasurable hx mg,
      ← integral_map_of_stronglyMeasurable (hx.prodMk hn) HH,
      ← event_product hG hξ hn hl ha,integral_prod _ hI]
  exact hu.symm.trans (ae_of_all _ fun w => hg (ξ w))

theorem translate_heat (f : ℝ → ℝ) (v x : ℝ) :
    (∫ z, heatKernel v (z-x) * f z) = smooth v f x := by
  rw [← integral_add_left_eq_self (fun z => heatKernel v (z-x) * f z) x]
  simp only [smooth,add_sub_cancel_left,zero_sub,heatKernel_neg]

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {D : ClockRoot.Driver P F a} {B : Local16.Strong.Fixed a}

def Realized (D : ClockRoot.Driver P F a) (B : Local16.Strong.Fixed a) (γ : ℝ)
    (Q : ℝ≥0 → Terminal) : Prop :=
  ∀ μ : State, ∃ (X : Paths.Process Ω) (z : Paths.Field Ω),
    SchemePath D B.scheme γ μ X z ∧ ∀ t, P.map (X t) = Q t μ

theorem ordinary_mean {Q : ℝ≥0 → Terminal} (hq : Realized D B γ Q)
    {t : ℝ≥0} (ht : 0 < t) : OrdinaryMean (Q t) (t:ℝ) := by
  intro μ f L hf
  obtain ⟨X,z,h,hmap⟩ := hq μ
  have hl := (regularized_bounds h (B:=μ.mass) le_rfl).1.heat.law
  obtain ⟨hi,he⟩ := Local18.borel_mean hl ht hf.measurable hf.nonneg hf.bound
  have hm := (hl t ht).1
  rw [← hmap]
  refine ⟨(integrable_map_measure hf.obs_meas.aestronglyMeasurable hm.aemeasurable).mpr hi,?_⟩
  rw [integral_map_of_stronglyMeasurable hm hf.obs_meas.stronglyMeasurable]
  exact he.trans (integral_congr_ae (ae_of_all _ (translate_heat f t)))

end Unified.Hit27
