import Unified.Local18.WindowHit

/-! Measurability in the cut and a finite first moment on each step.
The dominating constant is the initial reading for this solution. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}


def cutMean (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ)
    (g : HeatGrid) (n : ℕ) (A : Set ℝ) (s : ℝ) :=
  ∫ ω in cut X a b R d j C g n s.toNNReal,
    reading A (stepIndex n s.toNNReal) (X (stepIndex n s.toNNReal) ω) ∂P

theorem cut_mean_meas (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) {A : Set ℝ} (ha : MeasurableSet A) :
    Measurable (cutMean P X a b R d j C g n A) := by
  obtain ⟨Y,hm,he⟩ := path_version (fun t => (ad t).mono (F.le _) le_rfl) hc
  let k := fun z : ℝ × Ω => stepIndex n z.1.toNNReal
  have mk : Measurable k := by unfold k stepIndex; fun_prop
  have mj := (reading_joint ha).comp (mk.prodMk (hm.comp (mk.prodMk measurable_snd)))
  let S := {z : ℝ × Ω | z.2 ∈ cut X a b R d j C g n z.1.toNNReal}
  have ms : MeasurableSet S :=
    (show Measurable (fun z : ℝ × Ω => (z.2,z.1,(0:ℝ))) from by fun_prop)
      (cut_joint ad a b R d j C g n)
  convert ((mj.indicator ms).stronglyMeasurable.integral_prod_right' (ν := P)).measurable using 1
  funext s
  rw [cutMean,← integral_indicator (F.le _ _ (cut_meas ad a b R d j C g n _))]
  apply integral_congr_ae
  filter_upwards [he] with ω hw
  by_cases hg : ω ∈ cut X a b R d j C g n s.toNNReal
  · simp only [indicator_of_mem hg,indicator_of_mem (show (s,ω) ∈ S from hg),
      Function.comp_apply,Function.uncurry,k,hw]
  simp only [indicator_of_notMem hg,indicator_of_notMem (show (s,ω) ∉ S from hg)]

theorem cut_mean_integrable (q : PoleMeans P F X) (ad : Adapted F X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (init : ∀ᵐ ω ∂P, X 0 ω = μ)
    (fixed : Fixed X P) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ)
    {A : Set ℝ} (ha : MeasurableSet A) :
    IntegrableOn (cutMean P X a b R d j C g n A) (Ioc 0 (stepTime n/2)) := by
  refine Integrable.of_bound (cut_mean_meas ad hc a b R d j C g n ha).aestronglyMeasurable
    (∫ ω, reading A 0 (X 0 ω) ∂P) (ae_of_all _ fun s => ?_)
  let t := stepIndex n s.toNNReal
  have hn (ω) : 0 ≤ reading A t (X t ω) := by
    unfold reading
    split_ifs with ht
    · exact (heatRead_bound A (sub_pos.mpr ht) _).1
    exact measureReal_nonneg
  have e := reading_conditional q ad init fixed ha (show 0 ≤ t from bot_le)
    (index_le n _) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at e
  rw [cutMean,Real.norm_of_nonneg (integral_nonneg hn),e]
  exact setIntegral_le_integral (reading_integrable q ad init ha (index_le n _)) (ae_of_all _ hn)

theorem slices_integrable (q : PoleMeans P F X) (ad : Adapted F X)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (init : ∀ᵐ ω ∂P, X 0 ω = μ)
    (fixed : Fixed X P) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    IntegrableOn (slice P X a b R d j C g n) (Ioc 0 (stepTime n/2)) ∧
    IntegrableOn (fullSlice P X a b R d j C g n) (Ioc 0 (stepTime n/2)) := by
  have hi (i) := cut_mean_integrable q ad hc init fixed a b R d j C g n
    (A := heatWindow a b R i) measurableSet_Ioo
  constructor
  · refine (integrableOn_congr_fun ?_ measurableSet_Ioc).mpr (hi (n+1))
    intro s hs
    have eq := Real.coe_toNNReal s hs.1.le
    have ht := index_early n (show (s.toNNReal:ℝ) ≤ stepTime n/2 by rw [eq]; exact hs.2)
    have e : 1-(stepIndex n s.toNNReal:ℝ) = stepTime n-s := by rw [ht.1,eq]; ring
    simp only [cutMean,reading,ite_eq_left ht.2,e,slice]
  refine (integrableOn_congr_fun ?_ measurableSet_Ioc).mpr (hi n)
  intro s _
  rw [fullSlice,backward_read]
  rfl

end Unified.Local18
