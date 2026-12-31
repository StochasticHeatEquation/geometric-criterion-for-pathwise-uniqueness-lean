import Unified.DotTakeover.Halfline.HalflineLiteral
open Filter Set MeasureTheory Unified Unified.Mild SheTheorem SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice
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

theorem paired_lower_order_selected (side : H = Ioi d ∨ H = Iio d)
    (hc : ∀ᵐ ω ∂P, (observed D L ω).restrict (spatialSide H) = (observed E L ω).restrict (spatialSide H))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (Y t ω).toMeasure ≤ (U t ω).toMeasure ∧ (Y t ω).toMeasure ≤ (V t ω).toMeasure := by
  have mh := (open_side side).measurableSet
  have hb := restrictStart_support σ mh
  have hl := restrictStart_le σ H
  filter_upwards [hc,(boxes D L).1,(boxes E L).1,sparse_history D L,sparse_history E L,
      killed_trace D L β hk hg side hb hl,raw_trace D L σ b hk hg,raw_trace E L σ b hk hg]
    with ω hc' hD hE hsD hsE hY hU hV
  have hM := history_side mh hD hE hc' t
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

end SHEClosed.Actual.Takeover.Halfline
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed SHEClosed.Actual.Limit SHEClosed.Actual.Slice
variable {H : Set ℝ} {d : ℝ} {g : ℝ → ℝ} {B : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F F' : Filtration ℝ≥0 m} [F.IsComplete P] [F'.IsComplete P]
    {α : Index} {k : ℕ} (D : MarkedPRM α P F) (E : MarkedPRM α P F') (L : Layer α k)
    (σ : FiniteMeasure ℝ) {a γ : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "b" => SHEClosed.Conditional.Scheme.power (α:=a)
local notation "β" => restrictStart σ H
local notation "U" => rawPath D L σ b hk hg
local notation "V" => rawPath E L σ b hk hg
local notation "Y" => killedMeasure (H:=H) (d:=d) D L β hk hg

theorem halfline_mark_loss_selected (side : H = Ioi d ∨ H = Iio d)
    (h : Admissible a γ) (hc : ∀ᵐ ω ∂P, (observed D L ω).restrict (spatialSide H) = (observed E L ω).restrict (spatialSide H))
    {t : ℝ≥0} (ht : 0 < t) (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ω, ∫ x, g x ∂((U t ω : Measure ℝ).toSignedMeasure - (V t ω : Measure ℝ).toSignedMeasure).totalVariation ∂P) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂β) := by
  have hb := restrictStart_support σ (open_side side).measurableSet
  have hl := restrictStart_le σ H
  rw [← free_spread_literal mg pg bg σ (NNReal.coe_pos.mpr ht),
    ← killed_spread_literal side mg pg bg β t]
  exact halfline_loss_reduce mg pg bg
    ((raw_adapted D L σ b hk hg h t).mono (F.le _) le_rfl)
    ((raw_adapted E L σ b hk hg h t).mono (F'.le _) le_rfl)
    ((killed_measure_adapted_all D L β hk hg side hb hl h ht).mono (F.le _) le_rfl)
    (paired_lower_order_selected D E L σ hk hg side hc ht)
    (raw_mean_measure D L σ b hk hg h ht) (raw_mean_measure E L σ b hk hg h ht)
    (killed_mean_measure_all D L β hk hg side hb hl h ht)

#print axioms paired_lower_order_selected
#print axioms halfline_mark_loss_selected
end SHEClosed.Actual.Takeover.Halfline
