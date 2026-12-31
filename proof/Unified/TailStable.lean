import Unified.TailStableRisk
import Unified.BridgeDomain

/-! Conditional maximal tails for scalar stable compensated increments.
A deterministic restriction may depend on time, space and jump size. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
open Unified.BridgeScale
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F} {I : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ≥0 → ℝ → ℝ} {r T : ℝ≥0} {S : Set Point}

def amplitudeClock (a : Index) (H : Ω → ℝ≥0 → ℝ → ℝ) (r T : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc r T, ∫⁻ y, ‖H ω s y‖ₑ ^ a.val ∂volume
    ∂((volume : Measure ℝ).comap NNReal.toReal)

def markedSlice (H : Ω → ℝ≥0 → ℝ → ℝ) (r T : ℝ≥0) (S : Set Point) (z : Ω × Point) :=
  (S ∩ Prod.fst ⁻¹' Ioc r T).indicator
    (fun p : Point ↦ H z.1 p.1 p.2.1 * max p.2.2 0) z.2

def maximalConstant (a : Index) : ℝ≥0∞ := 25 * max 1 (C a)

theorem maximalConstant_finite (a : Index) : maximalConstant a < ∞ :=
  ENNReal.mul_lt_top (by norm_num) (max_lt ENNReal.one_lt_top (C_lt_top a))

variable (h : Measurable[F.predictable.prod (borel ℝ)]
    (fun p : (ℝ≥0 × Ω) × ℝ ↦ H p.1.2 p.1.1 p.2))
include h

theorem markedSlice_pred (hS : MeasurableSet S) (r T : ℝ≥0) :
    MarkedPredictable F (markedSlice H r T S) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω ↦ p.1) := SheTheorem.Picard.predictable_time (F := F)
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ ↦ (p.1.1,p.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  unfold MarkedPredictable
  convert Measurable.indicator (predictable_lift h) (hm (hS.inter
    (measurable_fst (show MeasurableSet (Ioc r T) from measurableSet_Ioc)))) using 1
  ext p
  simp [markedSlice,indicator]
  rfl

theorem spent_slice_le (S : Set Point) (r T : ℝ≥0) (ω : Ω) {ℓ : ℝ} (hl : 0 < ℓ) :
    spent a (fun z ↦ markedSlice H r T S z / ℓ) ω T ≤
      C a * (amplitudeClock a H r T ω / ENNReal.ofReal (ℓ ^ a.val)) := by
  let K := fun (w : Ω) (s : ℝ≥0) (y : ℝ) ↦ (Ioc r T).indicator (fun t ↦ H w t y / ℓ) s
  have hm : Measurable (fun p : Point ↦ K ω p.1 p.2.1 * max p.2.2 0) := by
    have hu : Measurable (fun p : Point ↦ H ω p.1 p.2.1 * max p.2.2 0) :=
      (predictable_lift h).measurable.comp measurable_prodMk_left
    convert (hu.div_const ℓ).indicator (measurable_fst (show MeasurableSet (Ioc r T) from measurableSet_Ioc)) using 1
    ext p
    by_cases hp : p.1 ∈ Ioc r T <;> simp [K,hp,div_mul_eq_mul_div]
  refine le_trans ?_ ((spent_amplitude (H := K) a ω T hm).trans ?_).le
  · refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ S ∩ Prod.fst ⁻¹' Ioc r T
    · have ht : p.1 ∈ Ioc r T := hp.2
      simp only [markedSlice,indicator_of_mem hp,K,indicator_of_mem ht,div_mul_eq_mul_div,le_refl]
    · simp [markedSlice,hp]
  · congr 1
    have ha := (zero_lt_one.trans a.property.1).le
    have hn := ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl a.val)).ne'
    unfold amplitudeClock
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ hn, ← lintegral_indicator (show MeasurableSet (Ioc r T) from measurableSet_Ioc)]
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioc r T
    · rw [indicator_of_mem (show s ∈ Ioc 0 T from Ioc_subset_Ioc_left bot_le hs),indicator_of_mem hs,
        ← lintegral_mul_const' _ _ hn]
      apply lintegral_congr
      intro y
      rw [show K ω s y = H ω s y / ℓ from indicator_of_mem hs _,Real.eNorm_eq_ofReal_abs,
        abs_div,abs_of_pos hl,ENNReal.ofReal_div_of_pos hl,ENNReal.div_rpow_of_nonneg _ _ ha,
        ENNReal.ofReal_rpow_of_nonneg hl.le ha,Real.eNorm_eq_ofReal_abs,div_eq_mul_inv]
    · simp [K,hs,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]

omit [IsProbabilityMeasure P] in
theorem localCost_slice (S : Set Point)
    (hc : ∀ᵐ ω ∂P, amplitudeClock a H r T ω < ∞) :
    LocalCost a P (markedSlice H r T S) := by
  intro t
  filter_upwards [hc] with ω hw
  have hh := spent_slice_le (a := a) h S r T ω (by norm_num : (0:ℝ) < 1)
  simp only [div_one,Real.one_rpow,ENNReal.ofReal_one] at hh
  refine lt_of_le_of_lt ?_ (hh.trans_lt (ENNReal.mul_lt_top (C_lt_top a) hw))
  unfold spent
  rw [← lintegral_indicator (show MeasurableSet {q : Point | q.1 ≤ t} from
    measurableSet_le measurable_fst measurable_const),
    ← lintegral_indicator (show MeasurableSet {q : Point | q.1 ≤ T} from
    measurableSet_le measurable_fst measurable_const)]
  apply lintegral_mono
  intro p
  by_cases ht : p.1 ≤ t
  · by_cases hT : p.1 ≤ T
    · simp [ht,hT]
    · have hp : p ∉ S ∩ Prod.fst ⁻¹' Ioc r T := fun hp ↦ hT hp.2.2
      simp [ht,hT,markedSlice,hp]
  · simp [ht]

theorem IsIntegral.tail_stable (hi : IsIntegral D (fun ω p ↦ markedSlice H r T S (ω,p)) I)
    (hS : MeasurableSet S) {G : Set Ω} (hG : MeasurableSet[F r] G)
    {ℓ : ℝ} (hl : 0 < ℓ) :
    P (G ∩ {ω | ∃ s ≤ T, ℓ < |I s ω|}) ≤
      maximalConstant a * ∫⁻ ω in G, min 1
        (amplitudeClock a H r T ω / ENNReal.ofReal (ℓ ^ a.val)) ∂P := by
  have hz (z : Ω × Point) (ht : z.2.1 ≤ r) : markedSlice H r T S z = 0 :=
    indicator_of_notMem (fun (hp : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T) ↦ ht.not_gt hp.2.1) _
  refine (IsIntegral.tail_mask hi (markedSlice_pred h hS r T) hG hz T hl).trans ?_
  unfold maximalConstant
  rw [mul_assoc,← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top (C_lt_top a)).ne]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ω
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  exact le_min ((min_le_left ..).trans (le_max_left ..))
    ((min_le_right ..).trans ((spent_slice_le h S r T ω hl).trans
      (mul_le_mul_left (le_max_right ..) _)))

variable [F.IsComplete P]

theorem Compensated.tail_stable (hi : Compensated D (markedSlice H r T S) I)
    (hS : MeasurableSet S) {G : Set Ω} (hG : MeasurableSet[F r] G)
    {ℓ : ℝ} (hl : 0 < ℓ) :
    P (G ∩ {ω | ∃ s ≤ T, ℓ < |I s ω|}) ≤
      maximalConstant a * ∫⁻ ω in G, min 1
        (amplitudeClock a H r T ω / ENNReal.ofReal (ℓ ^ a.val)) ∂P :=
  IsIntegral.tail_stable h hi.isIntegral hS hG hl

theorem MarkedPRM.exists_slice [F.IsRightContinuous] (D : MarkedPRM a P F)
    (hS : MeasurableSet S) (hc : ∀ᵐ ω ∂P, amplitudeClock a H r T ω < ∞) :
    ∃ I, Compensated D (markedSlice H r T S) I ∧ Adapted F I ∧
      Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun t ↦ I t ω) :=
  (D.exists_compensated_iff (markedSlice_pred h hS r T)).mpr (localCost_slice h S hc)

end Unified.Stable
#print axioms Unified.Stable.MarkedPRM.exists_slice
#print axioms Unified.Stable.Compensated.tail_stable
