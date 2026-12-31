import Unified.Local16.VectorPath

/-! Adaptedness on the original filtration survives almost-sure
pointwise limits, using completeness with respect to the original law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
theorem adapted_limit (P : Measure Ω) [F.IsComplete P] {Y : ℕ → Ω → E} {V : Ω → E} {t : ℝ≥0}
    (hm : ∀ n, Measurable[F t] (Y n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (V ω))) :
    Measurable[F t] V := by
  classical
  let S := {ω | Tendsto (fun n => Y n ω) atTop (𝓝 (V ω))}
  have hs : MeasurableSet[F t] S :=
    (Filtration.IsComplete.measurableSet_of_null (μ := P)
      (show P Sᶜ = 0 from mem_ae_iff.mp ht) t).of_compl
  have hk : Measurable[F t] (S.indicator V) := by
    let : MeasurableSpace Ω := F t
    refine measurable_of_tendsto_metrizable (f := fun n => S.indicator (Y n))
      (fun n => (hm n).indicator hs) (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases h : ω ∈ S
    · simp only [indicator_of_mem h]
      exact h
    · simp [h]
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hk hB)
  filter_upwards [ht] with ω hw
  simp only [mem_preimage,indicator_of_mem (show ω ∈ S from hw)]

theorem vector_adapt (h : Vector.Pred F H) (T : ℝ≥0)
    (hi : Integrable H ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) :
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) H
    Adapted F (fun t => J (min t T)) ∧
      ∀ᵐ ω ∂P, IsCadlag (fun t => J (min t T) ω) := by
  intro J
  have hw := (c.law_ae D hl hu hb T).mp (c.vector_one D hl hu hb h T hi)
  constructor
  · intro t
    let Y := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z)
      (Vector.grid a H n) (min t T)
    refine adapted_limit (P := P) (Y := Y) ?_ ?_
    · intro n
      let ι := ↥(Vector.quantize E n).range
      let w := fun i : ι => Vector.cell a h n i.val
      let v := fun i : ι => i.val
      have hm := (c.hilbert_martingale D hl hu hb w v T).1.1 t
      have he := (c.law_ae D hl hu hb T).mp (c.hilbert_raw D hl hu hb w v T)
      intro B hB
      apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hm.measurable hB)
      filter_upwards [he] with ω he'
      simp only [mem_preimage,Y,Vector.compensated,(Vector.partition a h n).2,he' (min t T)]
      rfl
    · filter_upwards [hw] with ω hw'
      exact Vector.compensated_limit h.measurable
        (measurable_const.add (c.predictable l hu).measurable) hw'.1 hw'.2 (min_le_right ..)
  · filter_upwards [hw] with ω hw'
    exact (Vector.cumulative_on T hw'.1).sub (Vector.cumulative_on T hw'.2)

end Unified.Local16.Control
