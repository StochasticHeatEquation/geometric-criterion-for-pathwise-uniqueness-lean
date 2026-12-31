import Unified.TailStableProj
import Unified.TailStable

/-! Finite-rank maximal tails. Sign events are enlarged to measurable hulls
before counting them, so no path regularity of the representatives is required. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
noncomputable section
namespace Unified.Stable
open Unified.Tail Unified.BridgeScale
variable {ι : Type*} [Fintype ι] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {G : Set Ω} {l : ℝ}

theorem sign_events (I : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hl : 0 < l) :
    P (G ∩ {ω | ∃ s ≤ T, l^2 < ∑ i, (I i s ω)^2}) ≤
      (16 * ∑ ε, P (G ∩ {ω | ∃ s ≤ T, l/2 < |proj ε (fun i ↦ I i s ω)|})) /
      (Fintype.card (ι → Bool) : ℝ≥0∞) := by
  let E := fun ε ↦ G ∩ {ω | ∃ s ≤ T, l/2 < |proj ε (fun i ↦ I i s ω)|}
  let V := fun ε ↦ (toMeasurable P (E ε)).indicator (1 : Ω → ℝ≥0∞)
  have hm (ε) : Measurable (V ε) :=
    measurable_const.indicator (measurableSet_toMeasurable ..)
  have hn := (measurable_const (a := (16:ℝ≥0∞))).mul
    (Finset.measurable_fun_sum Finset.univ fun ε _ ↦ hm ε)
  have he (ε) : ∫⁻ ω, V ε ω ∂P = P (E ε) := by
    rw [lintegral_indicator_one (measurableSet_toMeasurable ..),measure_toMeasurable]
  have hb := meas_ge_le_lintegral_div (μ := P) hn.aemeasurable
    (show (Fintype.card (ι → Bool) : ℝ≥0∞) ≠ 0 by positivity) (ENNReal.natCast_ne_top _)
  simp only [Pi.mul_apply] at hb
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum _ (fun ε _ ↦ hm ε)] at hb
  simp_rw [he] at hb
  refine (measure_mono ?_).trans hb
  rintro ω ⟨hw,s,hs,hx⟩
  have hh := ENNReal.ofReal_le_ofReal (sign_count (fun i ↦ I i s ω) (half_pos hl)
    (by rw [show 2 * (l/2) = l by ring]; exact (Real.lt_sqrt hl.le).mpr hx))
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split <;> norm_num)] at hh
  refine hh.trans (mul_le_mul_right (Finset.sum_le_sum fun ε _ ↦ ?_) 16)
  split
  · rename_i hε
    have hw' := subset_toMeasurable P (E ε) (show ω ∈ E ε from ⟨hw,s,hs,hε⟩)
    simp [V,hw']
  · simp

variable {a : Index} {r T : ℝ≥0} {S : Set Point}

def finiteConstant (a : Index) : ℝ≥0∞ := 1600 * max 1 (C a)

theorem finiteConstant_lt_top (a : Index) : finiteConstant a < ∞ :=
  ENNReal.mul_lt_top (by norm_num) (max_lt ENNReal.one_lt_top (C_lt_top a))

omit m in
theorem slice_norm (H : ι → Ω → ℝ≥0 → ℝ → ℝ) (z : Ω × Point) :
    Real.sqrt (∑ i, (markedSlice (H i) r T S z)^2) =
      markedSlice (fun ω s y ↦ Real.sqrt (∑ i, (H i ω s y)^2)) r T S z := by
  by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T
  · simp only [markedSlice,indicator_of_mem hz,mul_pow,← Finset.sum_mul]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (le_max_right ..)]
  · simp [markedSlice,hz]

omit m in
theorem spent_half (a : Index) (g : Ω × Point → ℝ) (ht : ∀ z, T < z.2.1 → g z = 0)
    (T' : ℝ≥0) (ω : Ω) (l : ℝ) :
    spent a (fun z ↦ g z / (l/2)) ω T' ≤ 4 * spent a (fun z ↦ g z / l) ω T := by
  unfold spent
  rw [← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_indicator (show MeasurableSet {q : Point | q.1 ≤ T'} from
      measurableSet_le measurable_fst measurable_const),
    ← lintegral_indicator (show MeasurableSet {q : Point | q.1 ≤ T} from
      measurableSet_le measurable_fst measurable_const)]
  apply lintegral_mono
  intro p
  by_cases hs : p.1 ≤ T'
  · by_cases hp : p.1 ≤ T
    · simp only [indicator_of_mem (show p ∈ {q : Point | q.1 ≤ T'} from hs),
        indicator_of_mem (show p ∈ {q : Point | q.1 ≤ T} from hp)]
      rw [show g (ω,p) / (l/2) = g (ω,p) / l - -(g (ω,p) / l) by ring]
      exact cost_diff le_rfl (abs_neg _).le
    · simp [hs,hp,ht (ω,p) (lt_of_not_ge hp)]
  · simp [hs]

variable {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
    [F.IsComplete P] [F.IsRightContinuous]

theorem finite_tail (H : ι → Ω → ℝ≥0 → ℝ → ℝ) (I : ι → ℝ≥0 → Ω → ℝ)
    (h : ∀ i, Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ ↦ H i p.1.2 p.1.1 p.2))
    (hi : ∀ i, Compensated D (markedSlice (H i) r T S) (I i))
    (_hS : MeasurableSet S) (hG : MeasurableSet[F r] G) (T' : ℝ≥0) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ∃ s ≤ T', l^2 < ∑ i, (I i s ω)^2}) ≤ finiteConstant a *
      ∫⁻ ω in G, min 1 (amplitudeClock a (fun ω s y ↦ Real.sqrt (∑ i, (H i ω s y)^2))
        r T ω / ENNReal.ofReal (l^a.val)) ∂P := by
  -- Measurability of the slice already follows from its compensated construction.
  let K := fun ω s y ↦ Real.sqrt (∑ i, (H i ω s y)^2)
  have hk : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ ↦ K p.1.2 p.1.1 p.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦ (h i).pow_const 2).sqrt
  have hz (i) (z : Ω × Point) (ht : z.2.1 ≤ r) : markedSlice (H i) r T S z = 0 :=
    indicator_of_notMem (fun (hp : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T) ↦ ht.not_gt hp.2.1) _
  have ht (z : Ω × Point) (ht : T < z.2.1) : markedSlice K r T S z = 0 :=
    indicator_of_notMem (fun (hp : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T) ↦ ht.not_ge hp.2.2) _
  have hb := tail_proj_sum hi hG hz T' (half_pos hl)
  simp_rw [slice_norm] at hb
  refine (sign_events I T' hl).trans ((ENNReal.div_le_iff (by positivity)
    (ENNReal.natCast_ne_top _)).mpr ((mul_le_mul_right hb 16).trans ?_))
  let A := fun ω ↦ amplitudeClock a K r T ω / ENNReal.ofReal (l^a.val)
  have he : (∫⁻ ω in G, min 1 (spent a (fun z ↦ markedSlice K r T S z / (l/2)) ω T') ∂P) ≤
      (4 * max 1 (C a)) * ∫⁻ ω in G, min 1 (A ω) ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
      (max_lt ENNReal.one_lt_top (C_lt_top a)).ne)]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [mul_min_of_nonneg _ _ zero_le,mul_one]
    apply le_min
    · exact (min_le_left ..).trans (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
    · rw [mul_assoc]
      exact (min_le_right ..).trans ((spent_half a _ ht T' ω l).trans
        (mul_le_mul_right ((spent_slice_le hk S r T ω hl).trans
          (mul_le_mul_left (le_max_right ..) _)) _))
  refine (mul_le_mul_right (mul_le_mul_right he _) _).trans_eq ?_
  unfold finiteConstant
  unfold A K
  ring
end Unified.Stable
#print axioms Unified.Stable.finite_tail
