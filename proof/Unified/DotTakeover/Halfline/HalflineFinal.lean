import Unified.DotTakeover.Halfline.HalflineKilledMean
import Unified.DotTakeover.Halfline.HalflineLossReduce
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice
def restrictStart (σ : FiniteMeasure ℝ) (H : Set ℝ) : FiniteMeasure ℝ :=
  ⟨σ.toMeasure.restrict H,inferInstance⟩

theorem restrictStart_support (σ : FiniteMeasure ℝ) {H : Set ℝ} (mh : MeasurableSet H) :
    ∀ᵐ y ∂(restrictStart σ H).toMeasure, y ∈ H :=
  ae_restrict_mem mh
theorem restrictStart_le (σ : FiniteMeasure ℝ) (H : Set ℝ) :
    (restrictStart σ H).toMeasure ≤ σ.toMeasure := Measure.restrict_le_self
def spatialSide (H : Set ℝ) := {z : Point | z.2.1 ∈ H}
theorem spatialSide_meas {H : Set ℝ} (mh : MeasurableSet H) : MeasurableSet (spatialSide H) :=
  (measurable_fst.comp measurable_snd) mh

theorem select_side {H : Set ℝ} (mh : MeasurableSet H) {α : Index} {k : ℕ} (L : Layer α k)
    {ν η : Measure Point} (he : ν.restrict (spatialSide H) = η.restrict (spatialSide H)) :
    (select L ν).restrict (spatialSide H) = (select L η).restrict (spatialSide H) := by
  have h := congrArg (fun m : Measure Point => (m.restrict (markSet L)).map (relabel L)) he
  have mH := spatialSide_meas mh
  have hp : relabel L ⁻¹' spatialSide H = spatialSide H := rfl
  unfold select
  rw [Measure.restrict_map (relabel_meas L) mH,Measure.restrict_map (relabel_meas L) mH,hp,
    Measure.restrict_restrict mH,Measure.restrict_restrict mH,inter_comm]
  rw [Measure.restrict_restrict (markSet_meas L),Measure.restrict_restrict (markSet_meas L)] at h
  exact h

theorem history_side {H : Set ℝ} (mh : MeasurableSet H) {k : ℕ} {ν η : Measure Point}
    (hv : Boxes k ν) (hη : Boxes k η) (he : ν.restrict (spatialSide H) = η.restrict (spatialSide H))
    (t : ℝ≥0) :
    (history k ν t : Measure Point).restrict (earlierH H t) =
      (history k η t : Measure Point).restrict (earlierH H t) := by
  change ((clean k ν).restrict (sector k t)).restrict (earlierH H t) =
    ((clean k η).restrict (sector k t)).restrict (earlierH H t)
  rw [clean_eq hv,clean_eq hη,Measure.restrict_restrict (earlierH_meas mh t),
    Measure.restrict_restrict (earlierH_meas mh t)]
  have h := congrArg (fun m : Measure Point => m.restrict (earlier t ∩ sector k t)) he
  rw [Measure.restrict_restrict ((earlier_meas t).inter (sector_meas k t)),
    Measure.restrict_restrict ((earlier_meas t).inter (sector_meas k t))] at h
  have e : earlierH H t ∩ sector k t = (earlier t ∩ sector k t) ∩ spatialSide H := by
    ext z
    simp [earlierH,spatialSide,and_assoc,and_comm,and_left_comm]
  rwa [e]

theorem density_order {u v : ℝ → ℝ≥0} (h : ∀ x, u x ≤ v x) :
    Paths.densityMeasure u ≤ Paths.densityMeasure v := by
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.coe_le_coe.mpr (h x)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F F' : Filtration ℝ≥0 m} [F.IsComplete P] [F'.IsComplete P]
    {α : Index} {k : ℕ} (D : MarkedPRM α P F) (E : MarkedPRM α P F') (L : Layer α k)
    (σ : FiniteMeasure ℝ) {γ : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) {H : Set ℝ} {d : ℝ}
local notation "b" => SHEClosed.Conditional.Scheme.power (α:=α.val)
local notation "p" => recipe L b hk hg
local notation "β" => restrictStart σ H
local notation "U" => rawPath D L σ b hk hg
local notation "V" => rawPath E L σ b hk hg
local notation "Y" => killedMeasure (H:=H) (d:=d) D L β hk hg

theorem paired_lower_order (side : H = Ioi d ∨ H = Iio d)
    (hc : ∀ᵐ ω ∂P, (D.N ω).restrict (spatialSide H) = (E.N ω).restrict (spatialSide H))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (Y t ω).toMeasure ≤ (U t ω).toMeasure ∧ (Y t ω).toMeasure ≤ (V t ω).toMeasure := by
  have mh := (open_side side).measurableSet
  have hb := restrictStart_support σ mh
  have hl := restrictStart_le σ H
  filter_upwards [hc,(boxes D L).1,(boxes E L).1,sparse_history D L,sparse_history E L,
      killed_trace D L β hk hg side hb hl,raw_trace D L σ b hk hg,raw_trace E L σ b hk hg]
    with ω hc' hD hE hsD hsE hY hU hV
  have hM := history_side mh hD hE (select_side mh L hc') t
  have hkilled (x : ℝ) : (killedStage (H:=H) (d:=d) D L β hk hg t ω x : ℝ) =
      killedField H d p β (history k (observed D L ω) t) t x :=
    killed_generated_at p β D L rfl side hb hl hD (hsD t) ht le_rfl x
  have hfullD (x : ℝ) : (rawStage D L σ b hk hg t ω x : ℝ) =
      field p σ 0 (history k (observed D L ω) t) t x :=
    generated_at_nonneg D L p σ le_rfl hD (hsD t) ht le_rfl x
  have hfullE (x : ℝ) : (rawStage E L σ b hk hg t ω x : ℝ) =
      field p σ 0 (history k (observed E L ω) t) t x :=
    generated_at_nonneg E L p σ le_rfl hE (hsE t) ht le_rfl x
  have hcmp (x : ℝ) := common_killed_domination p rfl side hb hl (hsD t) (hsE t)
    (NNReal.coe_pos.mpr ht) hM x
  rw [(hY t ht).1,(hU t ht).1,(hV t ht).1]
  constructor
  · refine (density_order fun x => NNReal.coe_le_coe.mp ?_).trans (Measure.le_add_right le_rfl)
    rw [hkilled,hfullD]
    exact (hcmp x).2.1
  · refine (density_order fun x => NNReal.coe_le_coe.mp ?_).trans (Measure.le_add_right le_rfl)
    rw [hkilled,hfullE]
    exact (hcmp x).2.2

theorem halfline_mark_loss_actual (side : H = Ioi d ∨ H = Iio d)
    (h : Admissible α.val γ) (hc : ∀ᵐ ω ∂P, (D.N ω).restrict (spatialSide H) = (E.N ω).restrict (spatialSide H))
    {t : ℝ≥0} (ht : 0 < t) {g : ℝ → ℝ} {B : ℝ}
    (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ω, ∫ x, g x ∂((U t ω : Measure ℝ).toSignedMeasure - (V t ω : Measure ℝ).toSignedMeasure).totalVariation ∂P) ≤
      2 * ((∫ x, g x ∂spread σ (NNReal.coe_pos.mpr ht)) - ∫ x, g x ∂killedSpread H d β t) := by
  have hb := restrictStart_support σ (open_side side).measurableSet
  have hl := restrictStart_le σ H
  exact halfline_loss_reduce mg pg bg
    ((raw_adapted D L σ b hk hg h t).mono (F.le _) le_rfl)
    ((raw_adapted E L σ b hk hg h t).mono (F'.le _) le_rfl)
    ((killed_measure_adapted D L β hk hg side hb hl h ht).mono (F.le _) le_rfl)
    (paired_lower_order D E L σ hk hg side hc ht)
    (raw_mean_measure D L σ b hk hg h ht) (raw_mean_measure E L σ b hk hg h ht)
    (killed_mean_measure D L β hk hg side hb hl h ht)

#print axioms paired_lower_order
#print axioms halfline_mark_loss_actual
end SHEClosed.Actual.Takeover.Halfline
