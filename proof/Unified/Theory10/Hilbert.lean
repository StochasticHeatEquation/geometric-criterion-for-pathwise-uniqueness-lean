import Unified.Theory10.ConditionalStops
import Unified.TailJump
import Unified.ClockTail

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M)
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E}

def vecTest (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) (p : ℝ≥0 × ℝ) := H p.1 ω p.2

def coordTest (H : ℝ≥0 → Ω → ℝ → E) (i : ι) (ω : Ω) (p : ℝ≥0 × ℝ) :=
  ⟪b i,vecTest H ω p⟫

def bandSet (U V : Set ℝ) : Set Point := Prod.snd ⁻¹' (U ×ˢ V)

include hb in
theorem finite_box (T : ℝ≥0) : IsFiniteMeasure (timeSpace.restrict (Ioc 0 T ×ˢ U)) := by
  have ht : ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) (Ioc 0 T) < ∞ := by
    refine lt_of_le_of_lt (Measure.comap_apply_le _ _ measurableSet_Ioc.nullMeasurableSet) ?_
    refine lt_of_le_of_lt (measure_mono (t := Icc (0:ℝ) (T:ℝ)) ?_) isCompact_Icc.measure_lt_top
    rintro _ ⟨t,h,rfl⟩
    exact ⟨t.val_nonneg,show (t:ℝ) ≤ T from h.2⟩
  apply isFiniteMeasure_restrict.mpr
  rw [timeSpace,Measure.prod_prod]
  exact ENNReal.mul_ne_top ht.ne hb.measure_lt_top.ne

theorem coord_pred (h : Pred F H) (i : ι) : testPred F (coordTest b H i) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hc : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => ⟪b i,H p.1.1 p.1.2 p.2⟫) :=
    component_pred b h i
  exact hc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] in
theorem coord_square
    (hf : ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))) (i : ι) :
    testSquare P T U (coordTest b H i) := by
  filter_upwards [hf] with ω hw using hw.const_inner (b i)

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem slice_eq (H : ℝ≥0 → Ω → ℝ → E) (i : ι) (T : ℝ≥0) {V : Set ℝ} (hv : V ⊆ Ioi 0) :
    markedSlice (fun ω s y => component b H i s ω y) 0 T (bandSet U V) =
      markPart T U V (coordTest b H i) := by
  funext z
  have e : bandSet U V ∩ Prod.fst ⁻¹' Ioc 0 T = Ioc 0 T ×ˢ U ×ˢ V := by
    ext p
    exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [markedSlice,markPart,e]
  by_cases hz : z.2 ∈ Ioc 0 T ×ˢ U ×ˢ V
  · rw [indicator_of_mem hz,indicator_of_mem hz,max_eq_left (le_of_lt (hv hz.2.2)),mul_comm]
    rfl
  rw [indicator_of_notMem hz,indicator_of_notMem hz]

include hu hb in
omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] [InnerProductSpace ℝ E] in
theorem jump_clock (a : Index) (hs : ∀ s ω y, y ∉ U → H s ω y = 0)
    (hf : ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))) :
    ∀ᵐ ω ∂P, clock a.val 0 T H ω ≠ ∞ := by
  have ha := zero_lt_one.trans a.property.1
  let μ := ((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 T)
  let ν := (volume : Measure ℝ).restrict U
  let := finite_box hb T
  filter_upwards [hf] with ω hw
  have hx : MemLp (vecTest H ω) (ENNReal.ofReal a.val) (timeSpace.restrict (Ioc 0 T ×ˢ U)) :=
    hw.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal a.property.2.le)
  have hi := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top hx.eLpNorm_lt_top
  have he : timeSpace.restrict (Ioc 0 T ×ˢ U) = μ.prod ν := (Measure.prod_restrict _ _).symm
  rw [he] at hw hi
  rw [ENNReal.toReal_ofReal ha.le,lintegral_prod _ (hw.aestronglyMeasurable.eNorm.pow_const _)] at hi
  apply ne_of_lt
  refine lt_of_eq_of_lt ?_ hi
  rw [clock,NNReal.coe_zero,Unified.Clock.time_comap]
  apply lintegral_congr
  intro s
  rw [Real.toNNReal_coe]
  change (∫⁻ y, ‖H s ω y‖ₑ ^ a.val) = ∫⁻ y in U, ‖H s ω y‖ₑ ^ a.val
  rw [← lintegral_indicator hu]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
  rw [indicator_of_notMem hy,hs s ω y hy,eNorm_zero,ENNReal.zero_rpow_of_pos ha]

end Unified.Theory10
