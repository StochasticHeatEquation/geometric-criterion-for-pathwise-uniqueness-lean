import Unified.Theory11.AtomicHilbertSelection14
import Unified.Theory11.StoppedAtomicScalar14

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Tail
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.StoppedSquare
open SHEG14.Noise (field time_clock)
variable {Ω E ι : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {w : ℝ → ℝ} {a : Index} {r T : ℝ≥0}

def vectorField (w : ℝ → ℝ) (H : ℝ≥0 → Ω → ℝ → E) (r T : ℝ≥0) (z : Ω × Point) :=
    (Ioc r T).indicator (fun s => w z.2.2.2 • H s z.1 z.2.2.1) z.2.1

/-- The exact selected-mark isometry density, without loss at the window endpoints. -/
theorem vector_mass (hp : Pred F H) (hw : Measurable w)
    (h2 : (∫⁻ z, ‖w z‖ₑ ^ (2:ℕ) ∂marks a) = 2) (ω : Ω) (r t : ℝ≥0) :
    (∫⁻ p, ‖vectorField w H r t (ω,p)‖ₑ ^ (2:ℕ) ∂intensity a) =
      2 * clock 2 r t H ω := by
  let V := fun q : Point => ‖H q.1 ω q.2.1‖ₑ ^ (2:ℕ) * ‖w q.2.2‖ₑ ^ (2:ℕ)
  have hm : Measurable V := by
    have hk : Measurable (fun q : Point => H q.1 ω q.2.1) := by
      simpa only [Function.comp_def,Real.toNNReal_coe] using
        hp.meas.comp (measurable_const (a := ω) |>.prodMk
          ((NNReal.continuous_coe.measurable.comp (measurable_fst (β := ℝ × ℝ))).prodMk
            measurable_snd.fst))
    exact (hk.eNorm.pow_const 2).mul ((hw.comp measurable_snd.snd).eNorm.pow_const 2)
  have he : (fun q : Point => ‖vectorField w H r t (ω,q)‖ₑ ^ (2:ℕ)) =
      (Ioc r t ×ˢ (univ : Set (ℝ × ℝ))).indicator V := by
    funext q
    by_cases hq : q.1 ∈ Ioc r t
    · simp [vectorField,hq,V,eNorm_smul,mul_pow,mul_comm]
    · simp [vectorField,hq,V]
  rw [he,lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    intensity,← Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ hm.aemeasurable,← time_clock,
    ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr
  intro s
  have hv : Measurable (fun q : ℝ × ℝ => V (s,q)) := hm.comp measurable_prodMk_left
  rw [lintegral_prod _ hv.aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr
  intro y
  dsimp only [V]
  rw [lintegral_const_mul _ (hw.eNorm.pow_const 2),h2,mul_comm]

theorem component_vectorField (b : HilbertBasis ι ℝ E) (i : ι) (z : Ω × Point) :
    Inner.inner ℝ (b i) (vectorField w H r T z) = field w (component b H i) r T z := by
  by_cases h : z.2.1 ∈ Ioc r T
  · simp [vectorField,field,h,component,inner_smul_right,mul_comm]
  · simp [vectorField,field,h]

/-- Stopping before a finite τ and masking a past event cuts the *actual*
integrand pointwise; the crossing jump stays in the compensated integral. -/
theorem field_cut_eq {G : Set Ω} {τ : Ω → ℝ≥0} (hτT : ∀ ω, τ ω ≤ T)
    (b : HilbertBasis ι ℝ E) (i : ι) (z : Ω × Point) :
    (G ×ˢ (univ : Set Point)).indicator
      (field w (component b H i) r T - (later τ).indicator (field w (component b H i) r T)) z =
      Inner.inner ℝ (b i) (G.indicator (fun ω => vectorField w H r (τ ω) (ω,z.2)) z.1) := by
  by_cases hG : z.1 ∈ G
  · have hGG : z ∈ G ×ˢ (univ : Set Point) := ⟨hG,mem_univ _⟩
    simp only [indicator_of_mem hG,indicator_of_mem hGG,Pi.sub_apply,component_vectorField]
    by_cases h : τ z.1 < z.2.1
    · have ht : z ∈ later τ := h
      have hz : z.2.1 ∉ Ioc r (τ z.1) := fun hx => h.not_ge hx.2
      simp [ht,vectorField,field,hz]
    · have ht : z ∉ later τ := h
      have he : z.2.1 ∈ Ioc r T ↔ z.2.1 ∈ Ioc r (τ z.1) := by
        constructor
        · exact fun hx => ⟨hx.1,le_of_not_gt h⟩
        · exact fun hx => ⟨hx.1,hx.2.trans (hτT _)⟩
      by_cases hz : z.2.1 ∈ Ioc r T
      · simp [ht,field,indicator_of_mem hz,indicator_of_mem (he.mp hz)]
      · simp [ht,field,indicator_of_notMem hz,indicator_of_notMem (fun h => hz (he.mpr h))]
  · have hGG : z ∉ G ×ˢ (univ : Set Point) := fun hz => hG hz.1
    simp [indicator_of_notMem hG,indicator_of_notMem hGG]

end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.vector_mass
#print axioms SHEG14.StoppedSquare.component_vectorField
#print axioms SHEG14.StoppedSquare.field_cut_eq
