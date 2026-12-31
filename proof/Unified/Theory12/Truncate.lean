import Unified.Theory12.Terminal

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

def markCut (K : ℝ) := (Set.Ioc (0:ℝ) K).indicator (fun z => z)

theorem cut_meas (K : ℝ) : Measurable (markCut K) :=
  measurable_id.indicator measurableSet_Ioc

theorem cut_integrable (a : Stable.Index) {K : ℝ} (hK : 0 < K) :
    Integrable (fun z => markCut K z ^ 2) (Stable.marks a) := by
  have hi : IntegrableOn (fun z : ℝ => z ^ 2) (Set.Ioc 0 K) (Stable.marks a) :=
    (Stable.small_square a (show 0 < K+1 by linarith)).mono_set fun _ h =>
      ⟨h.1, lt_of_le_of_lt h.2 (by linarith)⟩
  rw [show (fun z => markCut K z ^ 2) = (Set.Ioc (0:ℝ) K).indicator (fun z => z ^ 2) by
    ext z; unfold markCut Set.indicator; split <;> simp]
  exact (integrable_indicator_iff measurableSet_Ioc).mpr hi

def stamped (K : ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω × Stable.Point) :=
  f z.2.1 z.1 z.2.2.1 * markCut K z.2.2.2

def plain (f : ℝ≥0 → Ω → ℝ → ℝ) (z : (Ω × ℝ≥0) × ℝ) := f z.1.2 z.1.1 z.2

abbrev clockMeasure := (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)
abbrev baseMeasure (P : Measure Ω) := (P.prod clockMeasure).prod (volume : Measure ℝ)

theorem stamped_pred (K : ℝ) {f : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F f) :
    Stable.MarkedPredictable F (stamped K f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (Measurable.comp h (measurable_fst.prodMk measurable_snd.fst)).mul
    ((cut_meas K).comp measurable_snd.snd)

theorem stamped_energy (P : Measure Ω) [SFinite P] (a : Stable.Index) (K : ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) :
    (∫ z, stamped K f z ^ 2 ∂P.prod (Stable.intensity a)) =
      (∫ z, plain f z ^ 2 ∂baseMeasure P) * ∫ z, markCut K z ^ 2 ∂Stable.marks a := by
  let e := measurePreserving_prodAssoc P clockMeasure ((volume : Measure ℝ).prod (Stable.marks a))
  let d := measurePreserving_prodAssoc (P.prod clockMeasure) (volume : Measure ℝ) (Stable.marks a)
  have : SigmaFinite clockMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  erw [← e.integral_comp' (fun z => stamped K f z ^ 2), ← d.integral_comp',
    ← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => mul_pow _ _ _

omit [IsProbabilityMeasure P] in
theorem stamped_L2 (a : Stable.Index) {K : ℝ} (hK : 0 < K)
    {f : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F f) (hi : MemLp (plain f) 2 (baseMeasure P)) :
    MemLp (stamped K f) 2 (P.prod (Stable.intensity a)) := by
  rw [memLp_two_iff_integrable_sq (stamped_pred K h).measurable.aestronglyMeasurable]
  let e := measurePreserving_prodAssoc P clockMeasure ((volume : Measure ℝ).prod (Stable.marks a))
  let d := measurePreserving_prodAssoc (P.prod clockMeasure) (volume : Measure ℝ) (Stable.marks a)
  apply (e.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp
  apply (d.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp
  exact (hi.integrable_sq.mul_prod (cut_integrable a hK)).congr
    (ae_of_all _ fun z => (mul_pow _ _ _).symm)

theorem truncated_convolution (D : Stable.MarkedPRM a P F) {K T : ℝ}
    (hK : 0 < K) (hT : 0 < T) {f : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F f)
    (hi : MemLp (plain f) 2 (baseMeasure P)) :
    ∃ X : ℕ → ℝ × ℝ → Lp ℝ 2 P,
      (∀ n : ℕ, 0 < n → ∀ᵐ p ∂volume,
        ∃ hf, X n p = D.predictableIntegral
          (mark_pred (delta_measurable n T p) (stamped_pred K h)) hf) ∧
      Tendsto (fun n => ∫ p, ‖X n p‖ ^ 2) atTop (𝓝 0) :=
  marked_convolution D hT (stamped_pred K h) (stamped_L2 a hK h hi)

theorem truncated_terminal (D : Stable.MarkedPRM a P F) {K : ℝ}
    (hK : 0 < K) (v : ℝ) (g : ℝ →ᵇ ℝ) {f : ℝ≥0 → Ω → ℝ → ℝ}
    {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F f) (hi : MemLp (plain f) 2 (baseMeasure P))
    (hu : ∀ n, PredictableField F (u n)) (hiu : ∀ n, MemLp (plain (u n)) 2 (baseMeasure P))
    (hl : Tendsto (fun n => ∫ z, (plain (u n) z - plain f z)^2 ∂baseMeasure P) atTop (𝓝 0)) :
    Tendsto (fun n => markTestIntegral D (grid_meas n v g) (grid_bound n v g)
      (stamped_pred K (hu n)) (stamped_L2 a hK (hu n) (hiu n)))
      atTop (𝓝 (markTestIntegral D (line_meas v g) (line_bound v g)
        (stamped_pred K h) (stamped_L2 a hK h hi))) := by
  apply mark_terminal
  have hlim := hl.mul_const (∫ z, markCut K z ^ 2 ∂Stable.marks a)
  rw [zero_mul] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have he := stamped_energy P a K (fun t ω y => u n t ω y - f t ω y)
  simp only [stamped, sub_mul, plain] at he
  exact he.symm

end Unified.Theory12
