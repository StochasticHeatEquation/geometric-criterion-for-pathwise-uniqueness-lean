import Unified.Local18.NearMass
import Unified.RenewDensity

/-! The adapted càdlàg solution has a jointly measurable version. The
grid past uses only deterministic cuts of the original solution. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

theorem reading_joint {A : Set ℝ} (ha : MeasurableSet A) :
    Measurable (fun p : ℝ≥0 × FM => reading A p.1 p.2) := by
  have m : Measurable (fun p : (ℝ≥0 × FM) × ℝ =>
      evolve p.1.2 (1-(p.1.1:ℝ)) p.2) := by
    refine Absorption.joint_heat.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_const.sub ?_).prodMk measurable_snd))
    fun_prop
  have h := (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable
  unfold reading
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) h ?_
  exact ((Measure.measurable_coe ha).comp (measurable_subtypeVal.comp measurable_snd)).ennreal_toReal

theorem cut_joint (ad : Adapted F X) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    MeasurableSet {z : Ω × ℝ × ℝ | z.1 ∈ cut X a b R d j C g n z.2.1.toNNReal} := by
  have hm := F.le _ _ (lives_meas ad a b R d j C g n)
  simp only [cut,mem_inter_iff,mem_iUnion,mem_iInter,mem_ofPred_eq,ofPred_and,
    ofPred_exists,ofPred_forall]
  refine (measurable_fst hm).inter (MeasurableSet.iUnion fun l =>
    MeasurableSet.iInter fun i => ?_)
  have h : Measurable (backwardWindow X a b R n (g.time n i)) := by
    rw [backward_read]
    exact (reading_meas measurableSet_Ioo _).comp ((ad _).mono (F.le _) le_rfl)
  simp only [imp_iff_not_or,ofPred_or]
  exact (measurableSet_le measurable_const
    (measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd))).compl.union
    (measurableSet_le (h.comp measurable_fst) measurable_const)

omit [IsProbabilityMeasure P] in
theorem localHeat_meas (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (a b R : ℝ) (n : ℕ) (E : Set Ω) :
    AEMeasurable (localHeat X a b R n) (nearBase (P.restrict E) n) := by
  obtain ⟨Y,hm,he⟩ := path_version (fun t => (ad t).mono (F.le _) le_rfl) hc
  let k := fun z : Ω × ℝ × ℝ => stepIndex n z.2.1.toNNReal
  have mk : Measurable k := by unfold k stepIndex; fun_prop
  have mj := (reading_joint (A := heatWindow a b R n) measurableSet_Ioo).comp
    (mk.prodMk (hm.comp (mk.prodMk measurable_fst)))
  refine mj.aemeasurable.congr ?_
  unfold nearBase
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae he)] with z hz
  unfold localHeat
  rw [backward_read]
  dsimp only [Function.comp_apply,Function.uncurry,k]
  rw [hz]

omit [IsProbabilityMeasure P] in
theorem near_weight_meas (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) : weightMeas P X a b R d j C g n := by
  have h := localHeat_meas ad hc a b R n (lives X a b R d j C g n)
  have me : MeasurableSet {z : Ω × ℝ × ℝ |
      z.1 ∈ cut X a b R d j C g n z.2.1.toNNReal ∧ z.2.2 ∈ nearWindow a b R n ∧
      h.mk (localHeat X a b R n) z ∈ Ioc 0 (barrier d j C n)} :=
    (cut_joint ad a b R d j C g n).inter (((measurable_snd.comp measurable_snd)
      measurableSet_Ioo).inter (h.measurable_mk measurableSet_Ioc))
  refine ((h.measurable_mk.div_const (nearLength R)).ennreal_ofReal.indicator me).aemeasurable.congr ?_
  filter_upwards [h.ae_eq_mk] with z hz
  simp only [nearWeight,indicator,mem_ofPred_eq,← hz]
  split_ifs with h₁ h₂ h₃ <;> first | rfl | (simp only [← hz] at h₁; contradiction)

omit [IsProbabilityMeasure P] in
theorem field_meas {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    (ad : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    AEStronglyMeasurable (nearField X u a b R n) (nearLaw P X a b R d j C g n) ∧
    ∀ l : ℝ, AEStronglyMeasurable (tilted (localHeat X a b R n) (nearField X u a b R n) j l)
      (nearLaw P X a b R d j C g n) := by
  have h : AEMeasurable (localHeat X a b R n) (nearLaw P X a b R d j C g n) :=
    (localHeat_meas ad hc a b R n _).mono_ac (withDensity_absolutelyContinuous _ _)
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have mv : Measurable (fun z : Ω × ℝ × ℝ =>
      (u (1-stepTime n+z.2.1).toNNReal z.1 z.2.2 : ℝ)) := by
    apply NNReal.continuous_coe.measurable.comp
    exact hm.comp (((measurable_real_toNNReal.comp (measurable_const.add
      (measurable_fst.comp measurable_snd))).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))
  have mf : AEMeasurable (nearField X u a b R n) (nearLaw P X a b R d j C g n) :=
    (measurable_const.mul mv).aemeasurable.div h
  refine ⟨mf.aestronglyMeasurable,fun l => ?_⟩
  exact ((((aemeasurable_const.mul h).neg.exp).mul (h.pow_const (j-1))).mul
    (mf.pow_const j)).aestronglyMeasurable

end Unified.Local18
