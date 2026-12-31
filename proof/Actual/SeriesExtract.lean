import Actual.SeriesPast
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

abbrev Sample (ν : ProbabilityMeasure (Bundle I)) := NullMeasurableSpace (Bundle I) (ν : Measure (Bundle I))
abbrev prob (ν : ProbabilityMeasure (Bundle I)) : Measure (Sample ν) := (ν : Measure (Bundle I)).completion
def read (ν : ProbabilityMeasure (Bundle I)) (z : Sample ν) : Bundle I := z
instance prob_one (ν : ProbabilityMeasure (Bundle I)) : IsProbabilityMeasure (prob ν) :=
  ⟨measure_univ (μ:=(ν : Measure (Bundle I)))⟩

omit [Countable I] in
theorem measurable_read (ν : ProbabilityMeasure (Bundle I)) : Measurable (read ν) :=
  (measurable_id.nullMeasurable (μ:=(ν : Measure (Bundle I)))).measurable'

omit [Countable I] in
theorem map_read (ν : ProbabilityMeasure (Bundle I)) : (prob ν).map (read ν) = ν := by
  ext s hs
  rw [Measure.map_apply (measurable_read ν) hs]
  rfl

abbrev filtration (ν : ProbabilityMeasure (Bundle I)) := usual (prob ν) (fieldFilter (measurable_read ν))

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (M : I → FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Uₙ" => (fun n => pack (D n) (L n) M b (hp n) h.range)

theorem series_extract (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞)
    (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (Bundle I)),
      StrictMono φ ∧ TendstoInDistribution (fun n => Uₙ (φ n)) atTop (read ν) (fun n => Pn (φ n)) (prob ν) ∧
      ∀ i, RawRealization (prob ν) (filtration ν) (coord i ∘ read ν) := by
  obtain ⟨ν,φ,hφ,law⟩ := (pack_tight D L M b hp h hj hc hs).subseq (pack_meas D L M b hp h)
  have hl : TendstoInDistribution (fun n => Uₙ (φ n)) atTop (read ν) (fun n => Pn (φ n)) (prob ν) := by
    refine ⟨law.forall_aemeasurable,(measurable_read ν).aemeasurable,?_⟩
    have he : ((prob ν).map (read ν)).toProbabilityMeasure =
        ((ν : Measure (Bundle I)).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective ((map_read ν).trans Measure.map_id.symm)
    rw [he]
    exact law.tendsto
  exact ⟨φ,ν,hφ,hl,common_realization (measurable_read ν)
    (series_factor (fun n => D (φ n)) (fun n => L (φ n)) M b (fun n => hp (φ n)) h hl)⟩

end SHEClosed.Actual.Tight.Series
