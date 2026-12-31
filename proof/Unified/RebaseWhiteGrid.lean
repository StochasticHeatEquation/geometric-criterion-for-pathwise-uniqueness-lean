import Unified.RegularCoupling
import Mathlib.Probability.ConditionalProbability

/-! A dominated change of probability preserves the elementary Walsh formula.
The canonical bounded maps between the two L² spaces extend this comparison
to every square-integrable predictable field. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F G : Filtration ℝ≥0 m} {c : ℝ≥0∞} {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem white_pred_mono (hFG : F ≤ G) (h : PredictableField F H) : PredictableField G H := by
  have he : F.predictable ≤ G.predictable :=
    measurableSpace_le_predictable_of_measurableSet
      (fun _ ha => measurableSet_predictable_singleton_bot_prod (hFG _ _ ha))
      (fun i _ ha => measurableSet_predictable_Ioi_prod (hFG i _ ha))
  exact Measurable.mono h (MeasurableSpace.prod_mono he le_rfl) le_rfl

theorem white_local_mono (_hc : c < ∞) (hQ : Q ≤ c • P) (hl : LocallySquareIntegrable P H) :
    LocallySquareIntegrable Q H :=
  fun t => (hl t).filter_mono (Measure.absolutelyContinuous_of_le_smul hQ).ae_le

namespace WhiteTransport
open Transport (μ)
variable (hFG : F ≤ G) (hc : c < ∞) (hQ : Q ≤ c • P)

include hQ in
theorem field_dom [IsProbabilityMeasure P] : μ Q ≤ c • μ P := by
  unfold μ
  rw [← Measure.prod_smul_right,← Measure.prod_smul_left]
  exact Measure.prod_mono le_rfl (Measure.prod_mono hQ le_rfl)

def grid (a : GridRep P F) : GridRep Q G where
  count := a.count
  grid := a.grid
  data i :=
    { count := (a.data i).count
      cell := (a.data i).cell
      coeff := (a.data i).coeff
      measurable := fun k => ((a.data i).measurable k).mono (hFG _) le_rfl
      squareIntegrable := fun k => ((a.data i).squareIntegrable k).of_measure_le_smul hc.ne hQ }

theorem cast_class {A : Type*} [MeasurableSpace A] {M N : Measure A}
    (hc : c < ∞) (hn : N ≤ c • M) {f : A → ℝ}
    (hf : MemLp f 2 M) (hg : MemLp f 2 N) :
    Lp.LpToLpOfMeasureLeSMul hc.ne hn (hf.toLp f) = hg.toLp f := by
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
    (((Measure.absolutelyContinuous_of_le_smul hn).ae_eq hf.coeFn_toLp).trans hg.coeFn_toLp.symm)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoise P F) (V : WhiteNoise Q G)

theorem grid_field (a : GridRep P F) :
    Lp.LpToLpOfMeasureLeSMul hc.ne (field_dom hQ) a.field = (grid hFG hc hQ a).field := by
  exact cast_class hc (field_dom hQ) (a.grid.field_memLp a.data)
    ((grid hFG hc hQ a).grid.field_memLp (grid hFG hc hQ a).data)

theorem grid_value (hv : V.value = W.value) (a : GridRep P F) :
    Lp.LpToLpOfMeasureLeSMul hc.ne hQ (a.value W) = (grid hFG hc hQ a).value V := by
  let b := grid hFG hc hQ a
  have he : a.grid.integral a.data W = b.grid.integral b.data V := by
    ext ω
    simp only [b,grid,ElementaryGrid.integral,ElementarySlab.integral,blockIntegral,hv]
    rfl
  exact (cast_class hc hQ (a.grid.memLp_integral a.data W)
    (he.symm ▸ b.grid.memLp_integral b.data V)).trans
      (MemLp.toLp_congr _ (b.grid.memLp_integral b.data V) (Eventually.of_forall (congrFun he)))

theorem grid_limit {z : FieldL2 P} (hz : z ∈ (elementarySubspace P F).topologicalClosure)
    {a : ℕ → GridRep P F} (ha : Tendsto (fun n => (a n).field) atTop (𝓝 z)) :
    Tendsto (fun n => (a n).value W) atTop (𝓝 (closureIntegral W ⟨z,hz⟩)) := by
  simp_rw [← closureIntegral_grid W]
  exact ((closureIntegral W).continuous.tendsto _).comp (tendsto_subtype_rng.mpr ha)

include hc hQ in
theorem compare (hv : V.value = W.value) (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (μ P)) (hg : MemLp (zeroExtendField H) 2 (μ Q)) :
    (predictableIntegral W h hf : Ω → ℝ) =ᵐ[Q]
      (predictableIntegral V (white_pred_mono hFG h) hg : Ω → ℝ) := by
  have he : hf.toLp _ ∈ closure (range (GridRep.field (P := P) (F := F))) := h.mem_closure hf
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp he
  choose a ha using hz
  have ht : Tendsto (fun n => (a n).field) atTop (𝓝 (hf.toLp _)) := by simpa only [ha] using hlim
  have ht' : Tendsto (fun n => (grid hFG hc hQ (a n)).field) atTop (𝓝 (hg.toLp _)) := by
    simp_rw [← grid_field,← cast_class hc (field_dom hQ) hf hg]
    exact ((Lp.LpToLpOfMeasureLeSMul hc.ne (field_dom hQ)).continuous.tendsto _).comp ht
  have hx := grid_limit W (h.mem_closure hf) ht
  have hy := grid_limit V ((white_pred_mono hFG h).mem_closure hg) ht'
  have eq : Lp.LpToLpOfMeasureLeSMul hc.ne hQ (predictableIntegral W h hf) =
      predictableIntegral V (white_pred_mono hFG h) hg := by
    refine tendsto_nhds_unique ?_ hy
    simp_rw [← grid_value hFG hc hQ W V hv]
    exact ((Lp.LpToLpOfMeasureLeSMul hc.ne hQ).continuous.tendsto _).comp hx
  rw [← eq]
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm

end WhiteTransport
end Unified.Shift
