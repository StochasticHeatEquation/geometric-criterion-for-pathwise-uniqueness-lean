import Unified.Theory14.UsualPred

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] [Q.IsComplete]
    {D : Finset ℤ} {Y : Ω → Space D} {δ : Measure Raw} [SigmaFinite δ]

def graph (Y : Ω → Space D) (i : ↥D) (ω : Ω) : Measure (Ω × Raw) :=
  (driver Y i.val ω).map (Prod.mk ω)

/-- Measurability of the measure on the graph of the sample. The explicit
row construction avoids a finiteness assumption on the whole axis. -/
theorem graph_meas (hy : Measurable Y) (i : ↥D) : Measurable (graph Y i) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro B mb
  have he (ω : Ω) : graph Y i ω B =
      ∑' n : ℕ, ∑ k ∈ Finset.range (Y ω i n).1,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (ω,(Y ω i n).2 k) := by
    rw [graph,driver,on_site i,Measure.map_apply measurable_prodMk_left mb,
      rain_eval _ (measurable_prodMk_left mb)]
    apply tsum_congr
    intro n
    rw [hits,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : (ω,(Y ω i n).2 k) ∈ B <;> simp [h]
  simp_rw [he]
  apply Measurable.tsum
  intro n
  have h : Measurable (fun z : ℕ × Ω =>
      ∑ k ∈ Finset.range z.1,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (z.2,(Y z.2 i n).2 k)) := by
    apply measurable_from_prod_countable_right
    intro r
    dsimp only
    apply Finset.measurable_fun_sum
    intro k _
    exact (measurable_const.indicator mb).comp
      (show Measurable (fun ω : Ω => (ω,(Y ω i n).2 k)) by fun_prop)
  exact h.comp (show Measurable (fun ω : Ω => ((Y ω i n).1,ω)) by fun_prop)

theorem graph_rect (Y : Ω → Space D) (i : ↥D) {E : Set (Ω)} {B : Set Raw}
    (me : MeasurableSet E) (mb : MeasurableSet B) (ω : Ω) :
    graph Y i ω (E ×ˢ B) = E.indicator (fun _ => (1 : ℝ≥0∞)) ω * driver Y i.val ω B := by
  rw [graph,Measure.map_apply measurable_prodMk_left (me.prod mb)]
  by_cases he : ω ∈ E
  · have e : Prod.mk ω ⁻¹' (E ×ˢ B) = B := by ext; simp [he]
    simp [e,he]
  · have e : Prod.mk ω ⁻¹' (E ×ˢ B) = ∅ := by ext; simp [he]
    simp [e,he]

theorem graph_trim (hy : MeasurePreserving Y Q (law D δ)) (i : ↥D) (hz : δ zeroTime = 0) :
    (Q.prod δ).trim (field_le (usual Q (recorded hy.measurable)) δ) =
      (Q.bind (graph Y i)).trim (field_le (usual Q (recorded hy.measurable)) δ) := by
  apply field_ext
  rintro _ ⟨s,E,B,he,mb,fb,hb,rfl⟩
  have me := (usual Q (recorded hy.measurable)).le s _ he
  rw [Measure.bind_apply (me.prod mb) (graph_meas hy.measurable i).aemeasurable,Measure.prod_prod]
  simp_rw [graph_rect Y i me mb]
  exact mean_block hy hz i he mb fb hb

theorem raw_meas (hy : Measurable Y) (i : ↥D) {g : Ω × Raw → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun ω => ∫⁻ p, g (ω,p) ∂driver Y i.val ω) := by
  have h : Measurable (fun ω => ∫⁻ z, g z ∂graph Y i ω) :=
    (Measure.measurable_lintegral hg).comp (graph_meas hy i)
  simp_rw [graph,lintegral_map hg measurable_prodMk_left] at h
  exact h

theorem graph_integral (hy : MeasurePreserving Y Q (law D δ)) (i : ↥D) (hz : δ zeroTime = 0)
    {g : Ω × Raw → ℝ≥0∞} (hg : Measurable[field (usual Q (recorded hy.measurable)) δ] g) :
    (∫⁻ ω, ∫⁻ p, g (ω,p) ∂driver Y i.val ω ∂Q) =
      ∫⁻ ω, ∫⁻ p, g (ω,p) ∂δ ∂Q := by
  have hm := hg.mono (field_le (usual Q (recorded hy.measurable)) δ) le_rfl
  have eq := congrArg (fun μ : @Measure (Ω × Raw) (field (usual Q (recorded hy.measurable)) δ) =>
    ∫⁻ z, g z ∂μ) (graph_trim hy i hz)
  rw [lintegral_trim _ hg,lintegral_trim _ hg,lintegral_prod _ hm.aemeasurable,
    Measure.lintegral_bind (graph_meas hy.measurable i).aemeasurable hm.aemeasurable] at eq
  simp_rw [graph,lintegral_map hm measurable_prodMk_left] at eq
  exact eq.symm

end Unified.Theory14.Source.Lift
