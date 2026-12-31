import DM34Block
import CapWindow

/-! Integrating the cell against the strip cancels exactly one width.
The compensation in the finite equation therefore remains the large-mark tail. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
open Unified.Theory11
variable {I : Finset ℤ} {L : Model I} {x : Theory11.State I}
    {Y : Ω → Theory11.Path I}

omit m in
theorem cell_mean (hs : CoversActive L S T) {t : ℝ≥0} (ht : t ≤ T) (i : I)
    {ω : Ω} (hw : IsCadlag (Y ω)) :
    Theory12.average S.area (unmarked (gateAt t (block L Y i))) ω =
      ∫ s in Ioc 0 t, L.e i * L.b (Y ω s i) ∂Theory11.clock := by
  by_cases he : L.e i = 0
  · simp [Theory12.average,unmarked,gateAt,Theory12.before,block,ampAt,he]
  let f := (Ioo 0 t).indicator (fun s => ampAt L i (Y ω) s / L.l)
  let g := (spanCell L i).indicator (fun _ => (1:ℝ))
  have eq : (fun z => unmarked (gateAt t (block L Y i)) (ω,z)) =
      fun z : ℝ≥0 × ℝ => f z.1 * g z.2 := by
    ext z
    by_cases hp : 0 < z.1 <;> by_cases hq : z.1 < t <;>
      simp [unmarked,gateAt,Theory12.before,block,f,g,Set.indicator,hp,hq]
  have hT : Ioo (0:ℝ≥0) t ⊆ S.T := fun _ hu => hs.1 ⟨hu.1,hu.2.le.trans ht⟩
  have hB : spanCell L i ⊆ S.B := hs.2 i he
  have hlen : volume.real (spanCell L i) = L.l := by
    rw [spanCell,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left L.hl.le]
  let := clock_null
  unfold Theory12.average
  rw [eq,Strip.area,← Measure.prod_restrict,integral_prod_mul f g]
  unfold f g
  rw [integral_indicator measurableSet_Ioo,integral_indicator (show MeasurableSet (spanCell L i)
      from measurableSet_Ico),Measure.restrict_restrict_of_subset hT,
    Measure.restrict_restrict_of_subset hB,setIntegral_const,hlen,smul_eq_mul,mul_one,
    integral_div,div_mul_cancel₀ _ L.hl.ne']
  change (∫ s in Ioo 0 t, _ ∂Theory11.clock) = _
  rw [← integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (clock_pre hw)] with s h
  simp only [ampAt,h]

omit m in
theorem drift_split (a : Stable.Index) (K : ℝ) (hs : CoversActive L S T)
    {t : ℝ≥0} (ht : t ≤ T) (i : I) {ω : Ω} (hw : IsCadlag (Y ω)) :
    (∫ s in Ioc 0 t, drift L (compensation a K) (Y ω s) i ∂Theory11.clock) =
      (∫ s in Ioc 0 t, Theory11.heat L (Y ω s) i ∂Theory11.clock) -
        DC30.high a K * Theory12.average S.area (unmarked (gateAt t (block L Y i))) ω := by
  have hh : IntegrableOn (fun s => Theory11.heat L (Y ω s) i) (Ioc 0 t) Theory11.clock := by
    simpa [drift] using drift_int L 0 t i hw
  have hb : IntegrableOn (fun s => DC30.high a K * (L.e i * L.b (Y ω s i)))
      (Ioc 0 t) Theory11.clock := by
    simpa only [drift,Pi.sub_def,sub_sub_cancel,mul_assoc,DC30.high,compensation] using
      hh.sub (drift_int L (compensation a K) t i hw)
  rw [cell_mean hs ht i hw,← integral_const_mul,← integral_sub hh hb]
  simp only [drift,mul_assoc,DC30.high,compensation]

theorem eq_heat {L : Model (sites n)} (hl : L.l = 1 / (n : ℝ))
    (w : Theory11.Path (sites n)) (t : ℝ≥0) (i : sites n) :
    (∫ s in Ioc 0 t, Theory11.heat L (w s) i ∂Theory11.clock) =
      ∫ r in (0:ℝ)..(t:ℝ), (gen (sites n) (1/n) *ᵥ traj w r) i := by
  rw [(clock_pull _ _).1]
  simp only [traj,gen_test,Theory11.heat,ext0,zeroOutside,hl,add_comm]

end Unified.Laplace30.DualOrder.Mesh
