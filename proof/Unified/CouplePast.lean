import Unified.CoupleCut
import Unified.CoupleWalsh
import Unified.CouplePRM

/-! Conditional expectations of observations adapted to an ambient filtration
can use just the completed past observations of the driver. -/

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (W : WhiteNoise P F) (D : MarkedPRM a P F)

/-- Gaussian observations through time t, augmented by all P-null sets. -/
@[instance_reducible] def whitePast (t : ℝ≥0) : MeasurableSpace Ω :=
  (⨆ A : {A : NoiseSet // ∀ p ∈ A.carrier, p.1 ≤ (t:ℝ)},
    MeasurableSpace.comap (W.value A.val) inferInstance) ⊔
    generateFrom {s : Set Ω | P s = 0}

/-- Poisson counts through time t, augmented by all P-null sets. -/
@[instance_reducible] def jumpPast (t : ℝ≥0) : MeasurableSpace Ω :=
  (⨆ A : {A : Window a // ∀ p ∈ A.carrier, p.1 ≤ t},
    MeasurableSpace.comap (D.count A.val) inferInstance) ⊔
    generateFrom {s : Set Ω | P s = 0}

theorem whitePast_value (t : ℝ≥0) (A : NoiseSet) (hA : ∀ p ∈ A.carrier, p.1 ≤ (t:ℝ)) :
    Measurable[whitePast W t] (W.value A) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_left (le_iSup
    (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)} =>
      MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A,hA⟩))

theorem jumpPast_count (t : ℝ≥0) (A : Window a) (hA : ∀ p ∈ A.carrier, p.1 ≤ t) :
    Measurable[jumpPast D t] (D.count A) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_left (le_iSup
    (fun B : {B : Window a // ∀ p ∈ B.carrier, p.1 ≤ t} =>
      MeasurableSpace.comap (D.count B.val) inferInstance) ⟨A,hA⟩))

theorem whitePast_null (t : ℝ≥0) {S : Set Ω} (hs : P S = 0) : MeasurableSet[whitePast W t] S :=
  (le_sup_right : generateFrom {s : Set Ω | P s = 0} ≤ whitePast W t)
    S (measurableSet_generateFrom hs)

theorem jumpPast_null (t : ℝ≥0) {S : Set Ω} (hs : P S = 0) : MeasurableSet[jumpPast D t] S :=
  (le_sup_right : generateFrom {s : Set Ω | P s = 0} ≤ jumpPast D t)
    S (measurableSet_generateFrom hs)

theorem whitePast_mono : Monotone (whitePast W) :=
  fun _ t h => sup_le (iSup_le fun A =>
    (whitePast_value W t A.val fun p hp => (A.property p hp).trans h).comap_le) le_sup_right

theorem jumpPast_mono : Monotone (jumpPast D) :=
  fun _ t h => sup_le (iSup_le fun A =>
    (jumpPast_count D t A.val fun p hp => (A.property p hp).trans h).comap_le) le_sup_right

theorem whiteInput_past_cut (t : ℝ≥0) :
    whiteInput W ≤ whitePast W t ⊔ futureNoise W.value t :=
  whiteInput_cut_of_past W t (fun _ => whitePast_null W t) (whitePast_value W t)

theorem jumpInput_past_cut (t : ℝ≥0) :
    jumpInput D ≤ jumpPast D t ⊔ futureCounts D.count t :=
  jumpInput_cut_of_past D t (fun _ => jumpPast_null D t) (jumpPast_count D t)

variable [F.IsComplete P]

theorem whitePast_le (t : ℝ≥0) : whitePast W t ≤ F t ⊓ whiteInput W :=
  sup_le (iSup_le fun A =>
    le_inf (W.past t A.val A.property).comap_le (whiteInput_value W A.val).comap_le)
    (le_inf (generateFrom_le fun _ hs =>
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) hs t) le_sup_right)

theorem jumpPast_le (t : ℝ≥0) : jumpPast D t ≤ F t ⊓ jumpInput D :=
  sup_le (iSup_le fun A =>
    le_inf (D.past t A.val A.property).comap_le (jumpInput_count D A.val).comap_le)
    (le_inf (generateFrom_le fun _ hs =>
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) hs t) le_sup_right)

theorem white_causal (t : ℝ≥0) {f : Ω → ℝ} (hf : Integrable f P) (hm : Measurable[F t] f) :
    P[f | whiteInput W] =ᵐ[P] P[f | whitePast W t] :=
  condExp_of_past_cut (U := futureNoise W.value t) (F.le t) (iSup_le fun A => (W.measurable A.val).comap_le)
    (whiteInput_le W) (W.future t) (whitePast_le W t) (whiteInput_past_cut W t) hf hm

theorem jump_causal (t : ℝ≥0) {f : Ω → ℝ} (hf : Integrable f P) (hm : Measurable[F t] f) :
    P[f | jumpInput D] =ᵐ[P] P[f | jumpPast D t] :=
  condExp_of_past_cut (F.le t) (Shift.futureCounts_le D t)
    (jumpInput_le D) (D.future t) (jumpPast_le D t) (jumpInput_past_cut D t) hf hm

end Unified.Couple
