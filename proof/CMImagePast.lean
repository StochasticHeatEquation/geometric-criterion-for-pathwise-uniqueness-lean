import CMImageArray
import CellVersion

/-! The Borel sets of the driver array whose pullbacks are known at a cut.
This uses exactly the completed noise past of B106. Both interval edits
operate on this same information. No measurability of uncountable
intersections of input-coordinate events is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

variable [F.IsComplete P]

def arrayPast (t : ℝ≥0) : MeasurableSpace WhiteData :=
  (inferInstance : MeasurableSpace WhiteData) ⊓
    MeasurableSpace.map (whiteRecord W) (Couple.whitePast W t)

theorem arrayPast_le (t : ℝ≥0) :
    arrayPast W t ≤ (inferInstance : MeasurableSpace WhiteData) := inf_le_left

theorem arrayPast_iff (t : ℝ≥0) {S : Set WhiteData} :
    MeasurableSet[arrayPast W t] S ↔ MeasurableSet S ∧
      MeasurableSet[Couple.whitePast W t] (whiteRecord W ⁻¹' S) := Iff.rfl

theorem arrayPast_mono : Monotone (arrayPast W) := by
  intro t s h S hs
  exact ⟨hs.1,Couple.whitePast_mono W h _ hs.2⟩

theorem array_known (t : ℝ≥0) :
    @Measurable Ω WhiteData (F t) (arrayPast W t) (whiteRecord W) :=
  fun _ hs => ((Couple.whitePast_le W t).trans inf_le_left) _ hs.2

theorem left_factor {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableEq A] {t : ℝ≥0} {f : WhiteData → A} (hf : Measurable[arrayPast W t] f) :
    ∃ g : NoiseRecord → A, Measurable g ∧
      ∀ᵐ w ∂P.map (totalWhite W), f (wire w) = g (leftRecord t w) := by
  haveI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  have hle : Couple.whitePast W t ≤ aug P (W.rawFiltration t) := by
    refine sup_le (le_aug P (W.rawFiltration t)) (MeasurableSpace.generateFrom_le ?_)
    intro S hS
    refine ⟨∅,@MeasurableSet.empty _ (W.rawFiltration t),?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (show P S = 0 from hS)] with w hw
      using iff_of_false hw (notMem_empty _)
  have ha : Measurable[Couple.whitePast W t] (f ∘ whiteRecord W) := fun _ h => (hf h).2
  obtain ⟨g,hg,he⟩ := Cells.standard_factor ((left_meas t).comp (total_meas W))
    (ha.mono (hle.trans (aug_mono (raw_left W t))) le_rfl)
  exact ⟨g,hg,wire_ae W (measurableSet_eq_fun
    ((hf.mono (arrayPast_le W t) le_rfl).comp wire_meas) (hg.comp (left_meas t))) he⟩

theorem past_shift (t : ℝ≥0) {τ : WhiteData → WhiteData} (mτ : Measurable τ)
    (φ : PlaneL) (eq : τ ∘ wire = wire ∘ translate φ) :
    @Measurable _ _ (arrayPast W t) (arrayPast W t) τ := by
  classical
  intro S hS
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable[arrayPast W t] f := measurable_const.indicator hS
  obtain ⟨g,hg,he⟩ := left_factor W hf
  have hm : Measurable[Couple.whitePast W t]
      (fun ω => leftRecord t (translate φ (totalWhite W ω))) := by
    refine @Measurable.of_eval Ω NoiseSet (fun _ => ℝ) (Couple.whitePast W t) _ _ ?_
    exact fun A => (Couple.whitePast_value W t (leftSet A t) (fun _ h => h.2)).add_const _
  have ha : Measurable[Couple.whitePast W t] (fun ω => f (τ (whiteRecord W ω))) := by
    apply Strong.meas_mod_null (P:=P) (fun _ => Couple.whitePast_null W t) (hg.comp hm)
    filter_upwards [ae_of_ae_map (total_meas W).aemeasurable ((record_CM W φ).ae he)] with ω h
    exact h.symm.trans (congrArg f (congrFun eq (totalWhite W ω)).symm)
  refine ⟨mτ hS.1,?_⟩
  have heq : whiteRecord W ⁻¹' (τ ⁻¹' S) =
      (fun ω => f (τ (whiteRecord W ω))) ⁻¹' {1} := by
    ext ω
    by_cases h : τ (whiteRecord W ω) ∈ S <;> simp [f,indicator,h]
  change MeasurableSet[Couple.whitePast W t] (whiteRecord W ⁻¹' (τ ⁻¹' S))
  rw [heq]
  exact ha (measurableSet_singleton _)

theorem edit_past (t : ℝ≥0) (B : NoiseSet) :
    @Measurable _ _ (arrayPast W t) (arrayPast W t) (edit B) :=
  past_shift W t (edit_meas B) _ (edit_wire B)

theorem undo_past (t : ℝ≥0) (B : NoiseSet) :
    @Measurable _ _ (arrayPast W t) (arrayPast W t) (undo B) := by
  apply past_shift W t (undo_meas B) (-unitCell B)
  funext w i
  simp only [Function.comp_apply,undo,wire,translate,inner_neg_right]
  ring

theorem weight_fixed {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableEq A] {s : ℝ≥0} (B : NoiseSet) (hb : ∀ p ∈ B.carrier, (s:ℝ) < p.1)
    {w : WhiteData → A} (hw : Measurable[arrayPast W s] w) :
    ∀ᵐ a ∂P.map (whiteRecord W), w (edit B a) = w a := by
  obtain ⟨g,hg,he⟩ := left_factor W hw
  have hm := hw.mono (arrayPast_le W s) le_rfl
  rw [← wire_law W]
  apply (ae_map_iff wire_meas.aemeasurable
    (measurableSet_eq_fun (hm.comp (edit_meas B)) hm)).mpr
  filter_upwards [he,(record_CM W (unitCell B)).ae he] with z h h'
  change w (edit B (wire z)) = w (wire z)
  rw [show edit B (wire z) = wire (translate (unitCell B) z) from congrFun (edit_wire B) z,
    h',h]
  exact congrArg g (by simpa only [one_smul] using Cells.oldWhite_shift hb z 1)

theorem unit_past {t : ℝ≥0} (B : NoiseSet) (hb : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ))
    {Z : WhiteData → ℝ} (hm : Measurable Z)
    (hz : ∀ᵐ w ∂P.map (totalWhite W), Z (wire w) = unitCoord B w) :
    Measurable[arrayPast W t] Z := by
  have h : Measurable[Couple.whitePast W t] (Z ∘ whiteRecord W) :=
    Strong.meas_mod_null (P:=P) (fun _ => Couple.whitePast_null W t)
      ((Couple.whitePast_value W t B hb).div_const (Real.sqrt (volume.real B.carrier)))
      ((ae_of_ae_map (total_meas W).aemeasurable hz).mono fun _ h => h.symm)
  exact fun _ hs => ⟨hm hs,h hs⟩

end DotCM.Mix
#check @DotCM.Mix.arrayPast_le
#print axioms DotCM.Mix.arrayPast_le
#check @DotCM.Mix.arrayPast_iff
#print axioms DotCM.Mix.arrayPast_iff
#check @DotCM.Mix.arrayPast_mono
#print axioms DotCM.Mix.arrayPast_mono
#check @DotCM.Mix.array_known
#print axioms DotCM.Mix.array_known
#check @DotCM.Mix.left_factor
#print axioms DotCM.Mix.left_factor
#check @DotCM.Mix.past_shift
#print axioms DotCM.Mix.past_shift
#check @DotCM.Mix.edit_past
#print axioms DotCM.Mix.edit_past
#check @DotCM.Mix.undo_past
#print axioms DotCM.Mix.undo_past
#check @DotCM.Mix.weight_fixed
#print axioms DotCM.Mix.weight_fixed
#check @DotCM.Mix.unit_past
#print axioms DotCM.Mix.unit_past
