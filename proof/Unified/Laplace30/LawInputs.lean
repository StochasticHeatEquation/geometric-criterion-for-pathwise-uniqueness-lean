import Unified.Laplace30.Short
import Unified.Laplace30.Order
import Unified.Local18.BorelMean
import Unified.Local16.RegBoundsHeat
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Group.Integral

/-! Terminal-law adapters. The regularized mean comes from the project's
actual HeatLaw. Weak convergence of the terminal state on the original
space suffices for the one-dimensional mass passage. -/

open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30

universe u

local instance : BorelSpace State := Theory15.stateBorel

theorem smooth_original (t x : ℝ) (f : ℝ → ℝ) :
    smooth t f x = ∫ z, heatKernel t (z-x) * f z := by
  rw [← integral_add_left_eq_self (fun z => heatKernel t (z-x) * f z) x]
  simp only [smooth,add_sub_cancel_left,zero_sub,heatKernel_neg]

theorem ordinary_mean_at {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω)
    {X : Paths.Process Ω} {μ : State} (h : Local18.HeatLaw Q μ X)
    {T : ℝ≥0} (ht : 0 < T) {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    Integrable (obs f) (Q.map (X T)) ∧
      (∫ η, obs f η ∂Q.map (X T)) = ∫ x, smooth T f x ∂μ.toMeasure := by
  have hX := (h T ht).1
  obtain ⟨hi,he⟩ := Local18.borel_mean h ht hf.measurable hf.nonneg hf.bound
  refine ⟨(integrable_map_measure hf.obs_meas.aestronglyMeasurable hX.aemeasurable).mpr hi,?_⟩
  rw [integral_map hX.aemeasurable hf.obs_meas.aestronglyMeasurable]
  simp_rw [smooth_original]
  exact he

theorem ordinary_mean_of_heat {P : Terminal} {T : ℝ≥0} (ht : 0 < T)
    (h : ∀ μ, ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (X : Paths.Process Ω), Local18.HeatLaw Q μ X ∧ P μ = Q.map (X T)) :
    OrdinaryMean P T := by
  intro μ f L hf
  obtain ⟨Ω,m,Q,X,hq,he⟩ := h μ
  letI := m
  rw [he]
  exact ordinary_mean_at Q hq ht hf

theorem ordinary_mean_weak {Ω : Type u} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : ℝ} {μ : State}
    (data : Paths.WeakData Q F a μ X u)
    (op : RegularizedBounds.TrueOperator Q F X)
    (hm : Martingale (RegularizedBounds.mass X) F Q)
    {T : ℝ≥0} (ht : 0 < T) {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    Integrable (obs f) (Q.map (X T)) ∧
      (∫ η, obs f η ∂Q.map (X T)) = ∫ x, smooth T f x ∂μ.toMeasure :=
  ordinary_mean_at Q (RegularizedBounds.heat_law_without_fixed data op hm) ht hf

def asProbability (P : Measure State) (hp : IsProbabilityMeasure P) : ProbabilityMeasure State :=
  ⟨P,hp⟩

theorem weak_to_mass {P : ℕ → ProbabilityMeasure State} {Q : ProbabilityMeasure State}
    (h : Tendsto P atTop (𝓝 Q)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ η, g (mass η) ∂(P n : Measure State)) atTop
      (𝓝 (∫ η, g (mass η) ∂(Q : Measure State))) := by
  letI := Theory15.stateBorel
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (g.compContinuous ⟨mass,mass_cont⟩)

theorem weak_to_mass_process {Ω : Type u} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (X : Ω → State) (hX : Measurable X)
    (P : ℕ → Measure State) (hp : ∀ n, IsProbabilityMeasure (P n))
    (h : Tendsto (fun n => asProbability (P n) (hp n)) atTop
      (𝓝 (asProbability (Q.map X) ((Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance))))
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ η, g (mass η) ∂P n) atTop
      (𝓝 (∫ ω, g (mass (X ω)) ∂Q)) := by
  letI := Theory15.stateBorel
  have e := integral_map (μ := Q) hX.aemeasurable
    (g.continuous.comp mass_cont).aestronglyMeasurable
  simp only [Function.comp_apply] at e
  rw [← e]
  exact weak_to_mass h g

theorem Test.payoff_decreasing {f : ℝ → ℝ} {L : ℝ} (hf : Test f L)
    {μ ν : State} (h : μ.toMeasure ≤ ν.toMeasure) : payoff f ν ≤ payoff f μ :=
  exp_le_exp.mpr (neg_le_neg (integral_mono_measure h
    (ae_of_all _ hf.nonneg) (hf.int ν)))

def OrderedCouplings (P : Terminal) : Prop :=
  ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure →
    ∃ J : Measure (State × State), IsProbabilityMeasure J ∧
      J.map Prod.fst = P ν ∧ J.map Prod.snd = P μ ∧
      ∀ᵐ p ∂J, p.2.toMeasure ≤ p.1.toMeasure

theorem decreases_of_ordered_couplings {P : Terminal} (hp : OrderedCouplings P)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) : Decreases (value P f) := by
  intro μ ν hμ
  obtain ⟨J,ip,he₁,he₂,ho⟩ := hp μ ν hμ
  letI := ip
  have hm : Measurable (payoff f) := hf.obs_meas.neg.exp
  unfold value
  rw [← he₁, ← he₂, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono_ae
    ((hf.payoff_int (J.map Prod.fst)).comp_aemeasurable measurable_fst.aemeasurable)
    ((hf.payoff_int (J.map Prod.snd)).comp_aemeasurable measurable_snd.aemeasurable)
    (ho.mono fun _ h => hf.payoff_decreasing h)

end Unified.Laplace30
