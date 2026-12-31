import Unified.Local16.VectorBudget

/-! Maximal bound for a finite-window input dominated by a scalar cost. -/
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
  {g : Ω × Point → ℝ}

theorem vector_split (h : Vector.Pred F H) (hg : SimpleWindow a F g)
    (hd : ∀ z, ‖H z‖ ≤ |g z|) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) H
    let R := ∫⁻ z, cost (g z) ∂Q.prod (intensity a)
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
      2 * R / ENNReal.ofReal (ε/2)^2 + 3 * R / ENNReal.ofReal (ε/2) := by
  intro Q J R
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  let K := Vector.low g H
  let M := Q.prod ((intensity a).restrict (before T))
  have hk := Vector.low_pred h hg.pred
  have hi : Integrable H M := Vector.one_of_dom h hg hd T
  have hi' : Integrable K M := Vector.one_of_dom hk hg (fun z => (Vector.split_bound hd z).1) T
  have hs : Integrable (fun z => ‖K z‖^2) M := Vector.low_energy h hg hd T
  have hm : M ≤ Q.prod (intensity a) := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hb₁ : ENNReal.ofReal (3/2 * ∫ z, ‖K z‖^2 ∂M) ≤ 2 * R := by
    rw [ENNReal.ofReal_mul (by norm_num),ofReal_integral_eq_lintegral_ofReal hs
      (ae_of_all _ fun _ => sq_nonneg _)]
    refine mul_le_mul' (by norm_num) (le_trans (lintegral_mono ?_) (lintegral_mono' hm le_rfl))
    intro z
    change ENNReal.ofReal (‖K z‖^2) ≤ cost (g z)
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    exact (Vector.split_bound hd z).2.2.1
  have hb₂ : (∫⁻ z, ‖(H-K) z‖ₑ ∂M) ≤ R :=
    lintegral_mono' hm (fun z => (Vector.split_bound hd z).2.2.2)
  have h₁ := (c.vector_max D hl hu hb hk T (half_pos hε) hi' hs).trans
    (ENNReal.div_le_div_right hb₁ _)
  have h₂ := (c.vector_large D hl hu hb (Vector.pred_sub h hk) T (half_pos hε)).trans
    (ENNReal.div_le_div_right (mul_le_mul_right hb₂ 3) _)
  refine le_trans (measure_mono_ae ?_) ((measure_union_le ..).trans (add_le_add h₁ h₂))
  filter_upwards [c.vector_sub D hl hu hb h hk T hi hi'] with ω hw
  rintro ⟨t,ht,hgt⟩
  let U := Vector.compensated a D.N (fun z => 1+c.field l u z) K
  by_cases hx : ε/2 < ‖U t ω‖
  · exact Or.inl ⟨t,ht,hx⟩
  refine Or.inr ⟨t,ht,?_⟩
  rw [hw t ht]
  change ε/2 < ‖J t ω - U t ω‖
  linarith [norm_sub_norm_le (J t ω) (U t ω)]

end Unified.Local16.Control
