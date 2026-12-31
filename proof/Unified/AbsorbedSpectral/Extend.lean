import Unified.AbsorbedSpectral.Chart
import Mathlib.Topology.TietzeExtension

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (Chart tests Code code withinY density)
open Local17 Local17.Physical

variable {Φ : FM → ℝ} {γ c L : ℝ}

/-- A continuous extension of the genuine spectral chart. Values
outside its hull are used only for open-set tests, never as spectral data. -/
theorem chart_extend (a : chartData Φ) (L : ℝ) :
    ∃ H : Code → ℝ, Continuous H ∧
      ∀ p : Chart L, H p.val = (a L).choose p := by
  let f : C(Chart L,ℝ) := ⟨(a L).choose,(a L).choose_spec.1⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq (show IsClosed (Theory06.Vague.hull L) from isClosed_closure)
  refine ⟨g,g.continuous,fun p => ?_⟩
  exact congrArg (fun j : C(Chart L,ℝ) => j p) hg

theorem chart_compare (a : chartData Φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset (↥tests × ℕ), ∀ {μ ν : Measure ℝ},
      IsLocallyFiniteMeasure μ → IsLocallyFiniteMeasure ν →
      withinY μ L → withinY ν L →
      (∀ j ∈ J, |code μ j.1-code ν j.1| ≤ 1/((j.2:ℝ)+1)) →
      |chartValue a μ-chartValue a ν| < ε := by
  obtain ⟨J,hJ⟩ := chart_uniform_tests (a L).choose_spec.1 hε
  refine ⟨J,fun {μ ν} hμ hν hm hn htest => ?_⟩
  letI := hμ
  letI := hν
  let p : Chart L := ⟨code μ,Theory06.Vague.truncation hm⟩
  let q : Chart L := ⟨code ν,Theory06.Vague.truncation hn⟩
  have h := hJ (p,q) htest
  rw [chartValue_eq a hm,chartValue_eq a hn]
  exact h

theorem chart_extend_transformed (a : chartData Φ) {H : Code → ℝ}
    (hH : ∀ p : Chart L, H p.val = (a L).choose p)
    (hg : γ < 1) {f : ℝ → ℝ} (hf : control f)
    {p : Profile} {y : ℝ} (hp : atLevel (read p) y) (hy : y ≤ L) :
    H (transformedCode γ f p) = chartValue a (density (Theory06.Vague.transform γ f (read p))) := by
  have ht := transform_level hg hp hf.1.continuous.measurable.aemeasurable (ae_of_all _ hf.2.2)
  letI := Theory06.Vague.density_finite ht.1
  have hlev : withinY (density (Theory06.Vague.transform γ f (read p))) L :=
    ⟨ht.2.1,ht.2.2.trans hy⟩
  rw [chartValue_eq a hlev]
  exact hH ⟨_,Theory06.Vague.truncation hlev⟩

theorem chart_extend_finite (a : chartData Φ) {H : Code → ℝ}
    (hH : ∀ p : Chart L, H p.val = (a L).choose p)
    {μ : FM} (hμ : moment μ 128 ≤ L) :
    H (code (μ : Measure ℝ)) = Φ μ := by
  have b : withinY (μ : Measure ℝ) L := ⟨Theory06.Vague.moment_int μ (by norm_num),hμ⟩
  rw [← chartValue_finite a μ,chartValue_eq a b]
  exact hH ⟨_,Theory06.Vague.truncation b⟩

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.chart_extend
#print axioms Unified.AbsorbedSpectral.chart_compare
#print axioms Unified.AbsorbedSpectral.chart_extend_transformed
