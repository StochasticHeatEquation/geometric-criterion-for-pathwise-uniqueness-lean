import STV8SiteLocal
import DS5R17Price

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Group06.Disjoint
open DS5.Success.V8 (pullMass)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.WhitePush
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {t v : ℝ≥0} {D : Set Ω} {θ η : Ω → Ω}
    {Z : ℝ≥0 → Ω → ℝ}

/-- The likelihood can be random, provided it is known at the splice. -/
structure Change (P : Measure Ω) (F : Filtration ℝ≥0 m) (t : ℝ≥0)
    (D : Set Ω) (θ η : Ω → Ω) where
  dst : MeasurableSet[F t] D
  go : Measurable θ
  back : Measurable η
  forward : ∀ r, Measurable[F r,F r] θ
  inverse : ∀ r, Measurable[F r,F r] η
  right : Function.LeftInverse θ η
  abs : QuasiMeasurePreserving η P P
  w : Ω → ℝ≥0∞
  past : Measurable[F t] w
  fin : ∀ z, w z < ∞
  law : (P.restrict D).map η = P.withDensity w
  cap : ∃ L : ℝ≥0, (P.restrict D).map η ≤ (L:ℝ≥0∞) • P

variable (c : Change P F t D θ η)
include c

theorem Change.int {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable f ((P.restrict D).map η) := by
  obtain ⟨L,bd⟩ := c.cap
  exact (hf.smul_measure (ENNReal.coe_ne_top (r:=L))).mono_measure bd

theorem Change.integrable {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (D.indicator (fun z => f (η z))) P :=
  (integrable_indicator_iff (F.le _ _ c.dst)).mpr
    ((integrable_map_measure (c.int hf).aestronglyMeasurable c.back.aemeasurable).mp (c.int hf))

theorem Change.weighted {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable ((fun z => (c.w z).toReal) * f) P := by
  have h := c.int hf
  rw [c.law,integrable_withDensity_iff (c.past.mono (F.le t) le_rfl)
      (ae_of_all _ c.fin)] at h
  simpa only [Pi.mul_def,mul_comm] using h

theorem Change.read {f : Ω → ℝ} (hf : Measurable f) {B : Set Ω} (hb : MeasurableSet B) :
    ∫ z in B, D.indicator (fun z => f (η z)) z ∂P =
      ∫ z in θ ⁻¹' B, ((fun y => (c.w y).toReal) * f) z ∂P := by
  have pre : η ⁻¹' (θ ⁻¹' B) = B := by
    ext z
    change θ (η z) ∈ B ↔ z ∈ B
    rw [c.right z]
  rw [setIntegral_indicator (F.le _ _ c.dst),← Measure.restrict_restrict hb]
  conv_lhs => rw [← pre]
  rw [← integral_map c.back.aemeasurable hf.aestronglyMeasurable,
    ← Measure.restrict_map c.back (c.go hb)]
  rw [c.law,← integral_indicator (c.go hb),
    integral_withDensity_eq_integral_toReal_smul (c.past.mono (F.le _) le_rfl)
      (ae_of_all _ c.fin),← integral_indicator (c.go hb)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change (c.w z).toReal • (θ ⁻¹' B).indicator f z = _
    by_cases h : z ∈ θ ⁻¹' B
    · rw [indicator_of_mem h,indicator_of_mem h,Pi.mul_apply,smul_eq_mul]
    · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

theorem Change.mart (hz : Martingale (fun u : Icc t v => Z u.val) (interval F t v) P) :
    Martingale (fun u : Icc t v => pullMass D η Z u.val) (interval F t v) P := by
  have hm (u : Icc t v) : Measurable[F u.val] (Z u.val) :=
    (hz.stronglyAdapted u).measurable
  have ha (u : Icc t v) : StronglyMeasurable[F u.val] (pullMass D η Z u.val) :=
    (((hm u).comp (c.inverse _)).indicator (F.mono u.property.1 _ c.dst)).stronglyMeasurable
  refine ⟨ha,?_⟩
  intro i j le
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le i.val)
    (c.integrable (hz.integrable j)) (fun _ _ _ => (c.integrable (hz.integrable i)).integrableOn)
    ?_ (ha i).aestronglyMeasurable).symm
  intro B hb _
  have mb := F.le _ _ hb
  rw [c.read ((hm i).mono (F.le _) le_rfl) mb,c.read ((hm j).mono (F.le _) le_rfl) mb]
  have sm : StronglyMeasurable[F i.val] (fun z => (c.w z).toReal) :=
    (c.past.ennreal_toReal.mono (F.mono i.property.1) le_rfl).stronglyMeasurable
  have hc := condExp_mul_of_stronglyMeasurable_left sm (c.weighted (hz.integrable j))
    (hz.integrable j)
  have hZ : P[Z j.val | F i.val] =ᵐ[P] Z i.val := hz.condExp_ae_eq le
  have h := hc.trans ((Filter.EventuallyEq.rfl (f:=fun z => (c.w z).toReal)).mul hZ)
  rw [← setIntegral_condExp (F.le i.val) (c.weighted (hz.integrable j)) (c.forward i.val hb)]
  exact setIntegral_congr_ae (c.go mb) (h.symm.mono fun _ e _ => e)

end DS5.WhitePush
