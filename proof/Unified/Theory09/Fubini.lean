import Unified.Theory09.Cross
import Unified.MildDensity

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a α : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

def endTime (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :=
  (min (t : WithTop ℝ≥0) (σ ω)).untopA

omit m in
theorem endTime_le (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : endTime σ t ω ≤ t :=
  (WithTop.untopA_le_iff ((min_le_left ..).trans_lt (WithTop.coe_lt_top _)).ne).mpr (min_le_left ..)

omit m in
theorem endTime_eq (ht : ∀ ω, σ ω ≤ t) (ω : Ω) : (endTime σ t ω : WithTop ℝ≥0) = σ ω := by
  rw [endTime,min_eq_right (ht ω),WithTop.untopA_eq_untop ((ht ω).trans_lt
    (WithTop.coe_lt_top _)).ne,WithTop.coe_untop]

theorem stopped_finite (hσ : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ t) :
    IsFiniteMeasure (stopped P σ) := by
  constructor
  rw [stopped_as_restrict hσ,Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono (t := (univ : Set Ω) ×ˢ Ioc (0:ℝ) t) ?_) ?_
  · intro p hp
    exact ⟨trivial,hp.1,Real.toNNReal_le_iff_le_coe.mp
      (WithTop.coe_le_coe.mp (hp.2.trans (ht _)))⟩
  · rw [Measure.prod_prod,measure_univ,one_mul]
    exact measure_Ioc_lt_top

theorem stopped_fubini (hσ : IsStoppingTime F σ) (ht : ∀ ω, σ ω ≤ t)
    {G : Ω × ℝ → ℝ} (hi : Integrable G (stopped P σ)) :
    Integrable (fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)) P ∧
    (∫ ω, ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s) ∂volume ∂P) =
      ∫ p, G p ∂stopped P σ := by
  let E := {p : Ω × ℝ | 0 < p.2 ∧ (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1}
  have hm : MeasurableSet E :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter (cut_measurable hσ)
  rw [stopped_as_restrict hσ] at hi ⊢
  have hj := (integrable_indicator_iff hm).mpr hi
  have he (ω : Ω) : (∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)) =
      ∫ s, E.indicator G (ω,s) := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    have hs : s ∈ Ioc (0:ℝ) (endTime σ t ω : ℝ) ↔ (ω,s) ∈ E := by
      change (0 < s ∧ s ≤ _) ↔ 0 < s ∧ (s.toNNReal : WithTop ℝ≥0) ≤ σ ω
      rw [← Real.toNNReal_le_iff_le_coe,← WithTop.coe_le_coe,endTime_eq ht]
    by_cases h : (ω,s) ∈ E <;> simp only [indicator,hs,h,ite_true,ite_false]
  simp_rw [he]
  exact ⟨hj.integral_prod_left,(integral_prod _ hj).symm.trans (integral_indicator hm)⟩

variable [F.IsRightContinuous] [F.IsComplete P]

theorem stopped_test_integrable (H : Paths.PathData P F α μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    Integrable (fun p => Gaussian.pair (preState X p) f)
      (stopped P (shapeStop X u a j n T t)) := by
  have hσ := shapeStop_time H ha j n T t
  let := stopped_finite (P := P) hσ (t := t) (fun _ => min_le_left ..)
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hm := weightedMass_measurable H.predictable hf.1.continuous.measurable
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr
    ((stopped_left H _).mono fun _ h => h f)) (B*n) ?_
  filter_upwards [stopped_state H ha j n T t] with p hp
  exact (Clock.pairing_bound hB _).trans
    (mul_le_mul_of_nonneg_left hp.1 ((norm_nonneg _).trans (hB 0)))

theorem stopped_drift (H : Paths.PathData P F α μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a j n T t
    let A := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), Gaussian.drift X f ω s
    Integrable A P ∧ (∫ ω, A ω ∂P) =
      ∫ p, Gaussian.pair (preState X p) (deriv (deriv f)) ∂stopped P σ := by
  intro σ A
  have hd : Gaussian.IsTest (deriv (deriv f)) :=
    ⟨(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2,hf.2.deriv.deriv⟩
  obtain ⟨hi,he⟩ := stopped_fubini (shapeStop_time H ha j n T t) (t := t)
    (fun _ => min_le_left ..) (stopped_test_integrable H ha j n T t hd)
  have hx : A =ᵐ[P] fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ),
      Gaussian.pair (preState X (ω,s)) (deriv (deriv f)) := by
    filter_upwards [H.cadlag] with ω hω
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Mild.current_eq_left hω)] with s hs
    exact congrArg (fun ν => Gaussian.pair ν (deriv (deriv f))) hs
  exact ⟨hi.congr hx.symm,(integral_congr_ae hx).trans he⟩

end Unified.Theory09
