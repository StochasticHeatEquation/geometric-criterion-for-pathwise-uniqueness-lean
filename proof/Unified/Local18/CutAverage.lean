import Unified.Local18.GridDensity

/-! Reverse the order of averaging, keeping the evolving cut inside
the integrand and the whole-step survival event outside. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def cutRead (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ)
    (A : Set ℝ) (ω : Ω) (s : ℝ) : ℝ≥0∞ :=
  (cut X a b R d j C g n s.toNNReal).indicator (fun w =>
    ENNReal.ofReal (reading A (stepIndex n s.toNNReal) (X (stepIndex n s.toNNReal) w))) ω

omit [IsProbabilityMeasure P] in
theorem cut_read_meas (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) {A : Set ℝ} (ha : MeasurableSet A)
    (E : Set Ω) (ν : Measure ℝ) [SFinite ν] :
    AEMeasurable (Function.uncurry (cutRead X a b R d j C g n A)) ((P.restrict E).prod ν) := by
  obtain ⟨Y,hm,he⟩ := path_version (fun t => (ad t).mono (F.le _) le_rfl) hc
  let k := fun z : Ω × ℝ => stepIndex n z.2.toNNReal
  have mk : Measurable k := by unfold k stepIndex; fun_prop
  have mj := (reading_joint ha).comp (mk.prodMk (hm.comp (mk.prodMk measurable_fst)))
  let S := {z : Ω × ℝ | z.1 ∈ cut X a b R d j C g n z.2.toNNReal}
  have ms : MeasurableSet S :=
    (show Measurable (fun z : Ω × ℝ => (z.1,z.2,(0:ℝ))) from by fun_prop)
      (cut_joint ad a b R d j C g n)
  refine (mj.ennreal_ofReal.indicator ms).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae he)] with z hz
  by_cases hg : z.1 ∈ cut X a b R d j C g n z.2.toNNReal
  · simp only [Function.uncurry,cutRead,indicator_of_mem hg,indicator_of_mem (show z ∈ S from hg),
      Function.comp_apply,k,hz]
  simp only [Function.uncurry,cutRead,indicator_of_notMem hg,indicator_of_notMem (show z ∉ S from hg)]

theorem cut_average (q : PoleMeans P F X) (ad : Adapted F X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (init : ∀ᵐ ω ∂P, X 0 ω = μ)
    (fixed : Fixed X P) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ)
    {A : Set ℝ} (ha : MeasurableSet A) :
    ENNReal.ofReal (∫ s in Ioc 0 (stepTime n/2), cutMean P X a b R d j C g n A s) =
      ∫⁻ ω in lives X a b R d j C g n, ∫⁻ s in Ioc 0 (stepTime n/2),
        cutRead X a b R d j C g n A ω s ∂volume ∂P := by
  have nn (t : ℝ≥0) (ω : Ω) : 0 ≤ reading A t (X t ω) := by
    unfold reading
    split_ifs with ht
    · exact (heatRead_bound A (sub_pos.mpr ht) _).1
    exact measureReal_nonneg
  have hi := cut_mean_integrable q ad hc init fixed a b R d j C g n ha
  have hn (s) : 0 ≤ cutMean P X a b R d j C g n A s := integral_nonneg (nn _)
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    lintegral_lintegral_swap (f := cutRead X a b R d j C g n A)
      (cut_read_meas ad hc a b R d j C g n ha _ _)]
  apply lintegral_congr
  intro s
  have m := F.le _ _ (cut_meas ad a b R d j C g n s.toNNReal)
  have sub : cut X a b R d j C g n s.toNNReal ⊆ lives X a b R d j C g n := inter_subset_left
  simp only [cutRead]
  rw [lintegral_indicator m,Measure.restrict_restrict m,inter_eq_self_of_subset_left sub,cutMean]
  exact ofReal_integral_eq_lintegral_ofReal
    (reading_integrable q ad init ha (index_le n _)).integrableOn (ae_of_all _ (nn _))

end Unified.Local18
