import G19KilledMild
import SheTheorem.PredictableRead
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Killed
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C : Set Ω} {Θ : Ω → Ω}
    {α : ℝ} {b u : Field Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Plane → E}

structure BoundedMultiplier (F : Filtration ℝ≥0 m) (t T : ℝ≥0) (α : ℝ) (b : Field Ω) : Prop where
  pred_b : pred F b
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc t T, ∀ w y, ‖b s w y‖ ≤ B
  support : α = 2 ∨ ∃ L : ℝ, ∀ s ∈ Ioc t T, ∀ w y, y ∉ Icc (-L) L → b s w y = 0

structure KernelBound (K : Plane → E) : Prop where
  sm : StronglyMeasurable K
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖K p‖ ≤ B

def predInput (F : Filtration ℝ≥0 m) (h : Ω → Plane → E) : Prop :=
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  StronglyMeasurable (fun p : (ℝ≥0 × Ω) × ℝ => h p.1.2 ((p.1.1:ℝ),p.2))

theorem section_meas (h : pred F u) (w : Ω) : Measurable (read u w) := by
  have le : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ (⟨A,hA,rfl⟩ | ⟨s,A,hA,rfl⟩)
    · exact (measurableSet_singleton _).prod (F.le _ _ hA)
    exact measurableSet_Ioi.prod (F.le _ _ hA)
  have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono h (MeasurableSpace.prod_mono le le_rfl) le_rfl
  exact a.comp ((measurable_fst.real_toNNReal.prodMk (measurable_const (a:=w))).prodMk
    measurable_snd)

theorem drive_pred (hk : KernelBound K) (hb : pred F b) (hu : pred F u) :
    predInput F (drive K b u) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time
  have hp : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => ((p.1.1:ℝ),p.2)) :=
    (NNReal.continuous_coe.measurable.comp (ht.comp measurable_fst)).prodMk measurable_snd
  have mb : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => b p.1.1 p.1.2 p.2) := hb
  have mu : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  unfold predInput
  simp only [drive,read,Real.toNNReal_coe]
  exact (mb.mul mu).stronglyMeasurable.smul (hk.sm.comp_measurable hp)

theorem drive_two (hk : KernelBound K) (hb : BoundedMultiplier F t T α b)
    (hu : good P F t T u) : ∀ᵐ w ∂P, MemLp (drive K b u w) 2 (strip t T) := by
  obtain ⟨B,hB,bB⟩ := hb.bound
  obtain ⟨A,_,bA⟩ := hk.bound
  filter_upwards [hu.2] with w hw
  have h : StronglyMeasurable (drive K b u w) :=
    ((section_meas hb.pred_b w).mul (section_meas hu.1 w)).stronglyMeasurable.smul hk.sm
  refine MemLp.of_le_mul hw (c := B*A) h.aestronglyMeasurable ?_
  filter_upwards [strip_mem t T] with p hp
  rw [drive,norm_smul,norm_mul]
  calc
    _ ≤ B * ‖read u w p‖ * A := mul_le_mul
        (mul_le_mul_of_nonneg_right (bB _ hp w p.2) (norm_nonneg _))
        (bA p) (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))
    _ = _ := by ring

theorem bounded_strip (t T : ℝ≥0) (L : ℝ) :
    strip t T ((univ : Set ℝ) ×ˢ Icc (-L) L) ≠ ∞ := by
  rw [strip,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The stable loss of exponent is taken only on a finite spatial box.
All assumptions on the multiplier are local to the original open-left strip. -/
theorem drive_alpha (ha : α ≤ 2) (hk : KernelBound K)
    (hb : BoundedMultiplier F t T α b) (hu : good P F t T u) :
    ∀ᵐ w ∂P, MemLp (drive K b u w) (ENNReal.ofReal α) (strip t T) := by
  filter_upwards [drive_two hk hb hu] with w hw
  rcases hb.support with h|⟨L,hL⟩
  · simpa [h] using hw
  let S := (univ : Set ℝ) ×ˢ Icc (-L) L
  have hs : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have cut : MemLp (S.indicator (drive K b u w)) 2 (strip t T) :=
    hw.indicator hs.nullMeasurableSet
  have eq : S.indicator (drive K b u w) =ᵐ[strip t T] drive K b u w := by
    filter_upwards [strip_mem t T] with p hp
    by_cases a : p ∈ S
    · exact indicator_of_mem a _
    have hn : p.2 ∉ Icc (-L) L := fun y => a ⟨mem_univ _,y⟩
    have e : read b w p = 0 := hL _ hp w _ hn
    simp only [indicator_of_notMem a,drive,e,zero_mul,zero_smul]
  have he : ENNReal.ofReal α ≤ (2:ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal ha
  exact MemLp.ae_eq eq (cut.mono_exponent_of_measure_support_ne_top
    (s := S) (fun _ hn => indicator_of_notMem hn _) (bounded_strip t T L) he)

/-- The upstream restricted identity is stated for all predictable
integrands of finite local alpha-clock on this actual strip. -/
def RestrictedRule (P : Measure Ω) (F : Filtration ℝ≥0 m) (C : Set Ω) (Θ : Ω → Ω)
    (t T : ℝ≥0) (α : ℝ) (I : Integral Ω E) : Prop :=
  ∀ h : Ω → Plane → E, predInput F h →
    (∀ᵐ w ∂P, MemLp (h w) (ENNReal.ofReal α) (strip t T)) →
    I (pull C Θ h) =ᵐ[P] C.indicator (fun w => I h (Θ w))

theorem restricts_of_rule {I : Integral Ω E} (ha : α ≤ 2)
    (rule : RestrictedRule P F C Θ t T α I)
    (hk : KernelBound K) (hb : BoundedMultiplier F t T α b) :
    Restricts P F C Θ t T K I b := by
  intro u hu
  exact rule _ (drive_pred hk hb.pred_b hu.1) (drive_alpha ha hk hb hu)

end SHEUnified.Group19.Killed
end

#check @SHEUnified.Group19.Killed.BoundedMultiplier
#print axioms SHEUnified.Group19.Killed.BoundedMultiplier
#check @SHEUnified.Group19.Killed.KernelBound
#print axioms SHEUnified.Group19.Killed.KernelBound
#check @SHEUnified.Group19.Killed.predInput
#print axioms SHEUnified.Group19.Killed.predInput
#check @SHEUnified.Group19.Killed.section_meas
#print axioms SHEUnified.Group19.Killed.section_meas
#check @SHEUnified.Group19.Killed.drive_pred
#print axioms SHEUnified.Group19.Killed.drive_pred
#check @SHEUnified.Group19.Killed.drive_two
#print axioms SHEUnified.Group19.Killed.drive_two
#check @SHEUnified.Group19.Killed.bounded_strip
#print axioms SHEUnified.Group19.Killed.bounded_strip
#check @SHEUnified.Group19.Killed.drive_alpha
#print axioms SHEUnified.Group19.Killed.drive_alpha
#check @SHEUnified.Group19.Killed.RestrictedRule
#print axioms SHEUnified.Group19.Killed.RestrictedRule
#check @SHEUnified.Group19.Killed.restricts_of_rule
#print axioms SHEUnified.Group19.Killed.restricts_of_rule
