import Unified.RegularCoupling
import Mathlib.Probability.ConditionalProbability

/-! A bounded equivalent change of measure by a time-zero event preserves
the original complete filtration and the future law. -/

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {B : Set Ω}

def reweight (P : Measure Ω) (B : Set Ω) : Measure Ω :=
  (1 + P B)⁻¹ • (P + P.restrict B)

theorem reweight_apply (P : Measure Ω) (B S : Set Ω) :
    reweight P B S = (1+P B)⁻¹ * (P S + P.restrict B S) := by
  rw [reweight,smul_apply,add_apply,smul_eq_mul]

variable [IsProbabilityMeasure P]

private theorem weight_finite (P : Measure Ω) [IsProbabilityMeasure P] (B : Set Ω) :
    1 + P B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,measure_ne_top P B⟩

instance reweight_probability (P : Measure Ω) [IsProbabilityMeasure P] (B : Set Ω) :
    IsProbabilityMeasure (reweight P B) := by
  constructor
  rw [reweight_apply,Measure.restrict_apply_univ,measure_univ,
    ENNReal.inv_mul_cancel (by simp) (weight_finite P B)]

instance reweight_complete [F.IsComplete P] : F.IsComplete (reweight P B) := by
  constructor
  intro S hS t
  rw [reweight_apply] at hS
  have hs := (mul_eq_zero.mp hS).resolve_left (ENNReal.inv_ne_zero.mpr (weight_finite P B))
  exact Filtration.IsComplete.measurableSet_of_null ((le_self_add.trans_eq hs).antisymm zero_le) t

theorem reweight_le (P : Measure Ω) [IsProbabilityMeasure P] (B : Set Ω) :
    reweight P B ≤ (2:ℝ≥0∞) • P := by
  intro S
  rw [reweight_apply,smul_apply,smul_eq_mul,two_mul]
  exact (mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr le_self_add)).trans
    (add_le_add le_rfl (Measure.restrict_le_self S))

private theorem reweight_future (hB : MeasurableSet[F 0] B) {t : ℝ≥0}
    {g : MeasurableSpace Ω} (hg : g ≤ m) (hi : Indep (F t) g P) {T : Set Ω}
    (hT : MeasurableSet[g] T) : reweight (m:=m) P B T = P T := by
  let : MeasurableSpace Ω := m
  rw [reweight_apply,Measure.restrict_apply (hg _ hT),inter_comm,
    (Indep_iff _ _ _).mp hi _ _ (F.mono zero_le _ hB) hT,
    ← one_add_mul,← mul_assoc,ENNReal.inv_mul_cancel (by simp) (weight_finite P B),one_mul]

theorem rebase_indep (hB : MeasurableSet[F 0] B) {t : ℝ≥0}
    {g : MeasurableSpace Ω} (hg : g ≤ m) (hi : Indep (F t) g P) :
    Indep (F t) g (reweight (m:=m) P B) := by
  rw [Indep_iff]
  intro S T hS hT
  have hs := F.le t _ hS
  have he := (Indep_iff _ _ _).mp hi
  let : MeasurableSpace Ω := m
  rw [reweight_future hB hg hi hT,reweight_apply,reweight_apply,
    Measure.restrict_apply (hs.inter (hg _ hT)),Measure.restrict_apply hs,
    inter_right_comm S T B,he _ _ hS hT,he _ _ (hS.inter (F.mono zero_le _ hB)) hT,
    ← add_mul,mul_assoc]

theorem rebase_law (hB : MeasurableSet[F 0] B)
    {E : Type*} [MeasurableSpace E] {X : Ω → E} (hm : Measurable X)
    (hi : Indep (F 0) (MeasurableSpace.comap X inferInstance) P) :
    (reweight P B).map X = P.map X := by
  ext T hT
  rw [Measure.map_apply hm hT,Measure.map_apply hm hT]
  exact reweight_future hB (measurable_iff_comap_le.mp hm) hi ⟨T,hT,rfl⟩

/-- Equality of laws before and after tilting identifies the laws restricted
to the event, including when that event is null. -/
theorem reweight_cancel {E : Type*} [MeasurableSpace E] {X Y : Ω → E}
    (hm : Measurable X) (hn : Measurable Y)
    (hp : P.map X = P.map Y) (hq : (reweight P B).map X = (reweight P B).map Y) :
    (P.restrict B).map X = (P.restrict B).map Y := by
  ext T hT
  have he := congrArg (fun μ : Measure E => μ T) hp
  have he' := congrArg (fun μ : Measure E => μ T) hq
  simp only [Measure.map_apply hm hT,Measure.map_apply hn hT,reweight_apply] at he he' ⊢
  rw [he] at he'
  exact (ENNReal.add_right_inj (measure_ne_top P _)).mp
    ((ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (weight_finite P B))
      (ENNReal.inv_ne_top.mpr (by simp))).mp he')

end Unified.Shift
