import Unified.Local16.BiasSegmentInput
import Unified.DotTakeover.GroupSegmentResult

open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
namespace BiasSegmentGlue
open Unified.DotTakeover
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω} {J l i : ℕ} {k c K e p C : ℝ}
    {A : ℝ≥0 → Ω → ℝ}

theorem scale_eq (i : ℕ) : (prefixScale i : ℝ) = Segment.scale i := by
  simp [prefixScale,Segment.scale,div_pow]

theorem time_eq (J i : ℕ) : prefixTime J i = Segment.v J i := by
  apply NNReal.eq
  rw [prefixTime]
  change ((prefixScale i - prefixScale J : ℝ≥0) : ℝ) = ((Segment.scale i - Segment.scale J).toNNReal : ℝ)
  rw [← scale_eq,← scale_eq]
  norm_cast

theorem frac_eq (h : i ≤ l) : Segment.frac i l ^ c = (2:ℝ)^(-c*((l:ℝ)-i)) := by
  rw [Segment.frac,Segment.scale,← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ))]
  rw [show (1/2:ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),← Real.rpow_neg (by norm_num)]
  congr 1
  push_cast [Nat.cast_sub h]
  ring

theorem height_eq {v : ℝ≥0} (h : (v:ℝ) < 32 * Segment.scale i + Segment.v J i) (w : Ω) :
    biasLowHeight Y J k i v w = Segment.B Y k J i v w := by
  unfold biasLowHeight Segment.B heatPair HeatStart.evolve
  rw [scale_eq,time_eq]
  simp only [zero_sub]
  congr 1
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => SheTheorem.heatKernel_nonneg _ _)
    (by simpa only [zero_sub] using (HeatStart.slice_integrable (Y v w) (show 0 < 32 * Segment.scale i + Segment.v J i - (v:ℝ) by linarith) 0).aestronglyMeasurable)

theorem clock_eq (w : Ω) : clockIncrement A J l w = Segment.Δ A J l w := by
  simp [clockIncrement,Segment.Δ,time_eq]

theorem oscillation_eq (hil : i < l) (w : Ω) (hc : IsCadlag (fun t => Y t w)) :
    segmentOscillation Y J k i l w = ENNReal.ofReal (Segment.numerator Y k J l i w) := by
  let r := Segment.v J l
  let b := Segment.v J (l-1)
  have hr : r ≤ b := Segment.v_anti (Nat.sub_le l 1)
  have hb : b ≤ Segment.v J i := Segment.v_anti (by omega)
  have hh (t : ℝ≥0) (ht : t ∈ Icc r b) :
      biasLowHeight Y J k i t w = Segment.B Y k J i t w := by
    apply height_eq
    linarith [Segment.scale_pos i, NNReal.coe_le_coe.mpr (ht.2.trans hb)]
  have he := hh r ⟨le_rfl,hr⟩
  let f := fun t : ℝ≥0 => |Segment.B Y k J i t w - Segment.B Y k J i r w|
  have bd : BddAbove (f '' Icc r b) := Segment.swing_bdd hc hb r
  have ne : (f '' Icc r b).Nonempty := ⟨f r,r,⟨le_rfl,hr⟩,rfl⟩
  have hn : 0 ≤ sSup (f '' Icc r b) := Real.sSup_nonneg (by rintro _ ⟨_,_,rfl⟩; exact abs_nonneg _)
  unfold segmentOscillation Segment.numerator Segment.swing
  simp only [time_eq]
  let I := Icc (prefixTime J l) (prefixTime J (l-1))
  have hI : I = Icc r b := by simp [I,r,b,time_eq]
  change (⨆ t : I, ENNReal.ofReal |biasLowHeight Y J k i t w-biasLowHeight Y J k i r w|) =
    ENNReal.ofReal (sSup (f '' Icc r b))
  apply le_antisymm
  · apply iSup_le
    intro t
    have ht : (t:ℝ≥0) ∈ Icc r b := hI ▸ t.property
    rw [hh t ht,he]
    exact ENNReal.ofReal_le_ofReal (le_csSup bd ⟨t,ht,rfl⟩)
  · have hf : ∀ t : Icc r b, ENNReal.ofReal (f t) ≤
          ⨆ t : I, ENNReal.ofReal |biasLowHeight Y J k i t w-biasLowHeight Y J k i r w| := by
        intro t
        exact le_iSup_of_le (⟨t,hI.symm ▸ t.property⟩ : I) (by rw [hh t t.property,he])
    let S := ⨆ t : I, ENNReal.ofReal |biasLowHeight Y J k i t w-biasLowHeight Y J k i r w|
    by_cases hs : S = ∞
    · change _ ≤ S
      rw [hs]; exact le_top
    · have hS : sSup (f '' Icc r b) ≤ S.toReal := by
        apply csSup_le ne
        rintro _ ⟨t,ht,rfl⟩
        have hh := ENNReal.toReal_mono hs (hf ⟨t,ht⟩)
        simpa only [ENNReal.toReal_ofReal (show 0 ≤ f t from abs_nonneg _)] using hh
      change _ ≤ S
      rw [← ENNReal.ofReal_toReal hs]
      exact ENNReal.ofReal_le_ofReal hS

theorem score_eq (hil : i < l) (w : Ω) (hc : IsCadlag (fun t => Y t w))
    (hA : 0 ≤ clockIncrement A J l w) :
    segmentOscillation Y J k i l w /
      ENNReal.ofReal ((1+biasLowHeight Y J k i (prefixTime J l) w) *
        (2:ℝ)^(-c*((l:ℝ)-i))*(1+clockIncrement A J l w)^K) =
      ENNReal.ofReal (Segment.score Y A k c K J l i w) := by
  have h : (prefixTime J l:ℝ) < 32 * Segment.scale i + Segment.v J i := by
    rw [time_eq]
    linarith [Segment.scale_pos i,NNReal.coe_le_coe.mpr (Segment.v_anti hil.le : Segment.v J l ≤ Segment.v J i)]
  rw [oscillation_eq hil w hc,height_eq h w,time_eq,clock_eq,← frac_eq hil.le]
  unfold Segment.score
  have hd : 0 < (1 + Segment.B Y k J i (Segment.v J l) w) * Segment.frac i l ^ c *
      (1 + Segment.Δ A J l w)^K := by
    have hn := Segment.B_nonneg Y k J i (Segment.v J l) w
    have hs := (Segment.frac_mem i l).1
    rw [clock_eq] at hA
    positivity
  rw [ENNReal.ofReal_div_of_pos hd]

theorem factor_eq (w : Ω) (hc : IsCadlag (fun t => Y t w)) (hA : 0 ≤ clockIncrement A J l w) :
    segmentFactor Y A J k c K l w = ENNReal.ofReal (Segment.factor Y A k c K J l w) := by
  let M := (Finset.Ico 1 l).sup (fun i => (Segment.score Y A k c K J l i w).toNNReal)
  have hM : 0 ≤ (M:ℝ) := M.coe_nonneg
  unfold segmentFactor Segment.factor
  change max 1 (⨆ i : {i : ℕ // 1 ≤ i ∧ i < l}, _) = ENNReal.ofReal (max 1 (M:ℝ))
  rw [ENNReal.ofReal_max,ENNReal.ofReal_one]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [score_eq i.property.2 w hc hA]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i => (Segment.score Y A k c K J l i w).toNNReal)
          (Finset.mem_Ico.mpr i.property)))
  · have h (i : ℕ) (hi : i ∈ Finset.Ico 1 l) :
        ENNReal.ofReal (Segment.score Y A k c K J l i w) ≤
          ⨆ i : {i : ℕ // 1 ≤ i ∧ i < l}, segmentOscillation Y J k i l w /
            ENNReal.ofReal ((1+biasLowHeight Y J k i (prefixTime J l) w) *
              (2:ℝ)^(-c*((l:ℝ)-i.val))*(1+clockIncrement A J l w)^K) := by
        rw [← score_eq (Finset.mem_Ico.mp hi).2 w hc hA]
        exact le_iSup_of_le ⟨i,Finset.mem_Ico.mp hi⟩ le_rfl
    let T := (⨆ i : {i : ℕ // 1 ≤ i ∧ i < l}, segmentOscillation Y J k i l w /
            ENNReal.ofReal ((1+biasLowHeight Y J k i (prefixTime J l) w) *
              (2:ℝ)^(-c*((l:ℝ)-i.val))*(1+clockIncrement A J l w)^K))
    change ENNReal.ofReal (M:ℝ) ≤ T
    by_cases ht : T = ∞
    · rw [ht]; exact le_top
    · have hm : M ≤ T.toNNReal := by
        unfold M
        apply Finset.sup_le
        intro i hi
        change (ENNReal.ofReal (Segment.score Y A k c K J l i w)).toNNReal ≤ T.toNNReal
        exact ENNReal.toNNReal_mono ht (h i hi)
      rw [← ENNReal.coe_nnreal_eq]
      exact (ENNReal.coe_le_coe.mpr hm).trans (by rw [ENNReal.coe_toNNReal ht])

#print axioms factor_eq
#print axioms oscillation_eq
#print axioms scale_eq
#print axioms time_eq
#print axioms height_eq
end BiasSegmentGlue
end Unified.Local16
