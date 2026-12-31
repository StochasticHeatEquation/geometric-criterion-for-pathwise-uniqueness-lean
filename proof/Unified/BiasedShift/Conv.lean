import Unified.BiasedShift.Pair
import Unified.Local16.StoppedWeightedConvolution14
import Unified.Local16.SharpWeightedPredictable14

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Topology Unified.Theory15.AfterCut RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05 ShortInput05
open Unified.Theory15.AfterCut
open SHEG14.SharpWeighted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
  {α γ D : ℝ} {δ r s : ℝ≥0} {c : Scheme α} {d : Driver P F α}

def normC := 1+Real.sqrt sharpC
theorem normC_pos : 0 < normC := by unfold normC; positivity
theorem normC_ge_one : 1 ≤ normC := le_add_of_nonneg_right (Real.sqrt_nonneg _)
theorem sharp_norm_bound {E : Type*} [NormedAddCommGroup E] {x : E} (hx : ‖x‖^2 ≤ sharpC) : ‖x‖ ≤ normC := by
  have he : 0 ≤ sharpC := (sq_nonneg ‖x‖).trans hx
  have hh : ‖x‖ ≤ Real.sqrt sharpC := (Real.le_sqrt (norm_nonneg _) he).2 hx
  exact hh.trans (by unfold normC; linarith)

theorem segmentG_eq_test (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D) (c : Scheme α)
    (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) (τ : Ω → ℝ≥0) :
    segmentG r hs hD c γ X u τ =
      fun v ω z => test hs c γ D X u r τ v ω z • kernelC r hs hD (k α γ) v z := by
  funext v ω z
  unfold segmentG test exactWeight
  by_cases hz : 0 < v ∧ v ≤ τ ω <;> simp [hz,heatKernel_neg]

theorem segmentG_clock_bound (h : Range α γ) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (hD' : D ≤ 34) (hδ' : δ ≤ 1) (c : Scheme α) (τ : Ω → ℝ≥0) (ω : Ω) :
    Unified.Tail.clock α 0 δ (segmentG r hs hD c γ X u τ) ω ≤
      ENNReal.ofReal normC ^ α * Unified.Tail.clock α 0 δ (test hs c γ D X u r τ) ω := by
  rw [segmentG_eq_test]
  unfold Unified.Tail.clock
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htδ : t.toNNReal ≤ δ := Real.toNNReal_le_iff_le_coe.mpr ht.2
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro z
  have hk := sharp_norm_bound (kernelC_bound r hs hD hD' hδ' (k α γ) htδ z)
  dsimp only
  rw [eNorm_smul,ENNReal.mul_rpow_of_nonneg _ _ (a_pos h).le, mul_comm]
  apply mul_le_mul_left
  rw [← ofReal_norm]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hk) (a_pos h).le

theorem normalizedSquare_weightedField (r s : ℝ≥0) (α γ D : ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (ω : Ω) (t : ℝ≥0) :
    normalizedSquare D 0 (field u r s α γ) (initial X r s α γ D ω) t ω =
      ∫⁻ p, ‖weightedField X u r s α γ D ω p‖ₑ^2 ∂slab 0 t := by
  unfold normalizedSquare
  rw [slab_eq,Clock.spaceTime,NNReal.coe_zero]
  apply lintegral_congr
  intro p
  have hb : 0 < initial X r s α γ D ω := zero_lt_one.trans_le (initial_ge _ _ _ _ _ _ _)
  have hw : 0 ≤ exactWeight D p := heatKernel_nonneg _ _
  have hu : 0 ≤ (field u r s α γ p.1.toNNReal ω p.2 : ℝ) := NNReal.coe_nonneg _
  unfold weightedField
  rw [Real.eNorm_of_nonneg (div_nonneg (mul_nonneg hw hu) hb.le),div_eq_mul_inv,
    ENNReal.ofReal_mul (mul_nonneg hw hu),ENNReal.ofReal_mul hw,ENNReal.ofReal_coe_nnreal]
  unfold w exactWeight ClockRoot.read
  simp only [zero_sub,heatKernel_neg]
  ring

theorem normalizedSquare_prefix_bound {t : ℝ≥0} (ht : t ≤ δ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (r s : ℝ≥0) (α γ D : ℝ) (ω : Ω)
    (Z : E 0 δ) (hpre : (⇑Z) =ᵐ[slab 0 t] weightedField X u r s α γ D ω) :
    normalizedSquare D 0 (field u r s α γ) (initial X r s α γ D ω) t ω ^ (1/2:ℝ) ≤ ‖Z‖ₑ := by
  rw [normalizedSquare_weightedField,Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.memLp Z).aestronglyMeasurable,ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (subregion (r:=0) ht) le_rfl) le_rfl)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hpre] with p hp
  rw [hp,ENNReal.rpow_two]

theorem convolution_prefix_norm (r : ℝ≥0) (hs : 0 < s) (hD : 31+(δ:ℝ) ≤ D)
    (hD' : D ≤ 34) (hδ' : δ ≤ 1)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (ω : Ω) {t : ℝ≥0} (ht : t ≤ δ)
    (N : E 0 δ)
    (hpre : (⇑(initialTerm r hs hD α γ X ω + N)) =ᵐ[slab 0 t] weightedField X u r s α γ D ω) :
    normalizedSquare D 0 (field u r s α γ) (initial X r s α γ D ω) t ω ^ (1/2:ℝ) ≤
      ENNReal.ofReal (normC+‖N‖) := by
  apply (normalizedSquare_prefix_bound ht X u r s α γ D ω _ hpre).trans
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add_left (sharp_norm_bound
    (initialTerm_bound r hs hD hD' hδ' α γ X ω)) _))

end Unified.BiasedShift
