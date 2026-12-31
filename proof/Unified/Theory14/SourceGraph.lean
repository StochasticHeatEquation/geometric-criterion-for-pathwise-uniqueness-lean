import Unified.Theory14.SourcePred

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {D : Finset ℤ} {δ : Measure Raw} [SigmaFinite δ]

def graph (i : ↥D) (ω : Space D) : Measure (Space D × Raw) :=
  (noise D i.val ω).map (Prod.mk ω)

/-- Measurability of the measure on the graph of the sample. The explicit
row construction avoids a finiteness assumption on the whole axis. -/
theorem graph_meas (i : ↥D) : Measurable (graph i) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro B mb
  have he (ω : Space D) : graph i ω B =
      ∑' n : ℕ, ∑ k ∈ Finset.range (ω i n).1,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (ω,(ω i n).2 k) := by
    rw [graph,on_site i,Measure.map_apply measurable_prodMk_left mb,
      rain_eval _ (measurable_prodMk_left mb)]
    apply tsum_congr
    intro n
    rw [hits,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : (ω,(ω i n).2 k) ∈ B <;> simp [h]
  simp_rw [he]
  apply Measurable.tsum
  intro n
  have h : Measurable (fun z : ℕ × Space D =>
      ∑ k ∈ Finset.range z.1,
        B.indicator (fun _ => (1 : ℝ≥0∞)) (z.2,(z.2 i n).2 k)) := by
    apply measurable_from_prod_countable_right
    intro r
    dsimp only
    apply Finset.measurable_fun_sum
    intro k _
    exact (measurable_const.indicator mb).comp
      (show Measurable (fun ω : Space D => (ω,(ω i n).2 k)) by fun_prop)
  exact h.comp (show Measurable (fun ω : Space D => ((ω i n).1,ω)) by fun_prop)

theorem graph_rect (i : ↥D) {E : Set (Space D)} {B : Set Raw}
    (me : MeasurableSet E) (mb : MeasurableSet B) (ω : Space D) :
    graph i ω (E ×ˢ B) = E.indicator (fun _ => (1 : ℝ≥0∞)) ω * noise D i.val ω B := by
  rw [graph,Measure.map_apply measurable_prodMk_left (me.prod mb)]
  by_cases he : ω ∈ E
  · have e : Prod.mk ω ⁻¹' (E ×ˢ B) = B := by ext; simp [he]
    simp [e,he]
  · have e : Prod.mk ω ⁻¹' (E ×ˢ B) = ∅ := by ext; simp [he]
    simp [e,he]

theorem graph_trim (i : ↥D) (hz : δ zeroTime = 0) :
    ((law D δ).prod δ).trim (field_le D δ) =
      ((law D δ).bind (graph i)).trim (field_le D δ) := by
  apply field_ext
  rintro _ ⟨s,E,B,he,mb,fb,hb,rfl⟩
  have me := (history D).le s _ he
  rw [Measure.bind_apply (me.prod mb) (graph_meas i).aemeasurable,Measure.prod_prod]
  simp_rw [graph_rect i me mb]
  exact mean_block hz i he mb fb hb

theorem raw_meas (i : ↥D) {g : Space D × Raw → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun ω => ∫⁻ p, g (ω,p) ∂noise D i.val ω) := by
  have h : Measurable (fun ω => ∫⁻ z, g z ∂graph i ω) :=
    (Measure.measurable_lintegral hg).comp (graph_meas i)
  simp_rw [graph,lintegral_map hg measurable_prodMk_left] at h
  exact h

theorem graph_integral (i : ↥D) (hz : δ zeroTime = 0)
    {g : Space D × Raw → ℝ≥0∞} (hg : Measurable[field D δ] g) :
    (∫⁻ ω, ∫⁻ p, g (ω,p) ∂noise D i.val ω ∂law D δ) =
      ∫⁻ ω, ∫⁻ p, g (ω,p) ∂δ ∂law D δ := by
  have hm := hg.mono (field_le D δ) le_rfl
  have eq := congrArg (fun μ : @Measure (Space D × Raw) (field D δ) =>
    ∫⁻ z, g z ∂μ) (graph_trim i hz)
  rw [lintegral_trim _ hg,lintegral_trim _ hg,lintegral_prod _ hm.aemeasurable,
    Measure.lintegral_bind (graph_meas i).aemeasurable hm.aemeasurable] at eq
  simp_rw [graph,lintegral_map hm measurable_prodMk_left] at eq
  exact eq.symm

end Unified.Theory14.Source
