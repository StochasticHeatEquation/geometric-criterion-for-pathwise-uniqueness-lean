import Unified.Local16.VectorOne

/-! Maximal estimate for arbitrary predictable Hilbert fields in L¹∩L²
under the product of the terminal law and the original intensity. -/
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

theorem grid_max (h : Vector.Pred F H) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (hi : Integrable (fun z => ‖Vector.grid a H n z‖^2)
      ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.grid a H n)
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
      ENNReal.ofReal (3/2 * ∫ z, ‖Vector.grid a H n z‖^2
        ∂Q.prod ((intensity a).restrict (before T))) / ENNReal.ofReal ε ^ 2 := by
  intro Q J
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  let ι := ↥(Vector.quantize E n).range
  let w := fun i : ι => Vector.cell a h n i.val
  let v := fun i : ι => i.val
  obtain ⟨hd,he⟩ := Vector.partition a h n
  have hm := c.hilbert_max D hl hu hb w v hd T hε
  have hw := c.hilbert_raw D hl hu hb w v T
  have hz : intensity a (before 0) = 0 := by
    simpa [clockMass,before] using clockMass_zero a univ
  have hs : before T \ before 0 =ᵐ[intensity a] before T := sdiff_null_ae_eq_self hz
  rw [integral_prod _ hi,he,← Measure.restrict_congr_set hs]
  refine le_trans (measure_mono_ae ?_) hm
  filter_upwards [hw] with ω hω
  rintro ⟨t,ht,hgt⟩
  refine ⟨t,ht,?_⟩
  rw [hω t]
  unfold J Vector.compensated at hgt
  rw [he] at hgt
  exact hgt

theorem vector_max (h : Vector.Pred F H) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hi : Integrable H ((c.law D hl hu hb T).prod ((intensity a).restrict (before T))))
    (hs : Integrable (fun z => ‖H z‖^2)
      ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) H
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
      ENNReal.ofReal (3/2 * ∫ z, ‖H z‖^2 ∂Q.prod ((intensity a).restrict (before T))) /
        ENNReal.ofReal ε ^ 2 := by
  intro Q J
  obtain ⟨h₁,h₂⟩ := Vector.energy_limit a h.measurable _ hs
  apply Vector.max_limit _ (fun n => c.grid_max D hl hu hb h T hε n (h₁ n))
    (ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal (h₂.const_mul (3/2:ℝ)))
      (Or.inr (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hε))))
  filter_upwards [c.vector_one D hl hu hb h T hi] with ω hw
  intro t ht
  exact Vector.compensated_limit h.measurable (measurable_const.add (c.predictable l hu).measurable)
    hw.1 hw.2 ht

end Unified.Local16.Control
