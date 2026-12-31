import Unified.Local16.VectorCut

/-! Cauchy property in probability, uniformly on a fixed horizon, for
the small-jump integral under the tilted law. -/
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

omit [CompleteSpace E] in
theorem vector_sub {K : Ω × Point → E} (h : Vector.Pred F H) (k : Vector.Pred F K) (T : ℝ≥0)
    (hi : Integrable H ((c.law D hl hu hb T).prod ((intensity a).restrict (before T))))
    (ki : Integrable K ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z)
    ∀ᵐ ω ∂Q, ∀ t ≤ T, J (H-K) t ω = J H t ω - J K t ω := by
  intro Q J
  filter_upwards [c.vector_one D hl hu hb h T hi,c.vector_one D hl hu hb k T ki] with ω hw kw
  intro t ht
  have hs : before t ⊆ before T := fun _ hp => le_trans hp ht
  simp only [J,Vector.compensated,Pi.sub_apply,smul_sub]
  rw [integral_sub (hw.1.mono_set hs) (kw.1.mono_set hs),
    integral_sub (hw.2.mono_set hs) (kw.2.mono_set hs),sub_sub_sub_comm]

theorem vector_cauchy (h : Vector.Pred F H) (T : ℝ≥0)
    (hi : Integrable (fun z => ‖H z‖^2)
      ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) {ε : ℝ} (hε : 0 < ε) :
    let Q := c.law D hl hu hb T
    let J := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.cut H n)
    Tendsto (fun p : ℕ × ℕ => Q {ω | ∃ t ≤ T, ε < ‖J p.1 t ω - J p.2 t ω‖}) atTop (𝓝 0) := by
  intro Q J
  obtain ⟨hs,he⟩ := Vector.diff_energy h hi
  have hb' := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal (he.const_mul (3/2:ℝ)))
    (Or.inr (pow_ne_zero 2 (ENNReal.ofReal_ne_zero_iff.mpr hε)))
  rw [mul_zero,ENNReal.ofReal_zero,ENNReal.zero_div] at hb'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' (fun _ => zero_le) ?_
  intro p
  have h₁ := Vector.cut_pred h p.1
  have h₂ := Vector.cut_pred h p.2
  have i₁ := Vector.cut_one h hi p.1
  have i₂ := Vector.cut_one h hi p.2
  refine le_trans (measure_mono_ae ?_)
    (c.vector_max D hl hu hb (Vector.pred_sub h₁ h₂) T hε (i₁.sub i₂) (hs p))
  filter_upwards [c.vector_sub D hl hu hb h₁ h₂ T i₁ i₂] with ω hw
  rintro ⟨t,ht,hgt⟩
  exact ⟨t,ht,by rw [hw t ht]; exact hgt⟩

end Unified.Local16.Control
