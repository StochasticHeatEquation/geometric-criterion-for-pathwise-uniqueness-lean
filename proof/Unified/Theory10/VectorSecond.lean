import Unified.Theory10.Second

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {K J : ℝ≥0 → Ω → E}

instance box_sigma (S : ℝ≥0) (U : Set ℝ) : SigmaFinite (box S U) := by
  have : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  unfold box timeSpace
  infer_instance

def power (S : ℝ≥0) (U : Set ℝ) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :=
  ∫⁻ p, ‖vecTest H ω p‖ₑ ^ 2 ∂box S U

def Square (P : Measure Ω) (S : ℝ≥0) (U : Set ℝ) (H : ℝ≥0 → Ω → ℝ → E) :=
  ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (box S U)

omit [CompleteSpace E] [SecondCountableTopology E] [InnerProductSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem vec_meas (h : Pred F H) :
    Measurable (fun p : Ω × ℝ≥0 × ℝ => vecTest H p.1 p.2) := by
  have hx := Measurable.mono h (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  exact hx.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
omit [SecondCountableTopology E] in
theorem power_meas (h : Pred F H) (S : ℝ≥0) (U : Set ℝ) : Measurable (power S U H) :=
  ((vec_meas h).eNorm.pow_const (2 : ℕ)).lintegral_prod_right'

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem parseval_en (x : E) : ‖x‖ₑ ^ 2 = ∑' i, ‖⟪b i,x⟫‖ₑ ^ 2 := by
  have hp := b.hasSum_norm_inner_sq x
  have he := congrArg ENNReal.ofReal hp.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable] at he
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using he.symm

variable [Countable ι]

set_option maxHeartbeats 650000 in
omit [CompleteSpace E] [SecondCountableTopology E] in
theorem coord_sum (P : Measure Ω) (h : Pred F H) (S : ℝ≥0) (U : Set ℝ) :
    (∫⁻ ω, power S U H ω ∂P) =
      ∑' i, ∫⁻ ω, ∫⁻ p, ‖coordTest b H i ω p‖ₑ ^ 2 ∂box S U ∂P := by
  have hm (i : ι) : Measurable (fun z : Ω × ℝ≥0 × ℝ => ‖coordTest b H i z.1 z.2‖ₑ ^ 2) :=
    ((show Continuous (fun v : E => ⟪b i,v⟫) by fun_prop).measurable.comp (vec_meas h)).eNorm.pow_const (2 : ℕ)
  have hz (i : ι) : Measurable (fun ω => ∫⁻ p, ‖coordTest b H i ω p‖ₑ ^ 2 ∂box S U) :=
    (hm i).lintegral_prod_right'
  rw [← lintegral_tsum (fun i => (hz i).aemeasurable)]
  apply lintegral_congr
  intro ω
  have hm' (i : ι) : Measurable (fun p => ‖coordTest b H i ω p‖ₑ ^ 2) :=
    (hm i).comp measurable_prodMk_left
  rw [← lintegral_tsum (fun i => (hm' i).aemeasurable)]
  exact lintegral_congr fun p => parseval_en b (vecTest H ω p)

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hm in
theorem vector_second (h : Pred F H) (hf : Square P S U H)
    (hi : (∫⁻ ω, power S U H ω ∂P) ≠ ∞)
    (hk : Jump b D H 0 S (bandSet U (Ioc 0 M)) K) (T : ℝ≥0) :
    let Q := capMeasure D (upperBand a T hu hb hm)
    (∫⁻ ω, ‖K S ω‖ₑ ^ 2 ∂Q) = second a M * ∫⁻ ω, power S U H ω ∂Q := by
  intro Q
  have hK : Measurable (K S) := (hk.1 S).mono (F.le _) le_rfl
  have hc (i : ι) : Measurable (fun ω => ‖⟪b i,K S ω⟫‖ₑ ^ 2) :=
    ((show Continuous (fun v : E => ⟪b i,v⟫) by fun_prop).measurable.comp hK).eNorm.pow_const (2 : ℕ)
  refine (lintegral_congr (μ := Q) (fun ω => parseval_en b (K S ω))).trans ?_
  rw [lintegral_tsum (fun i => (hc i).aemeasurable),coord_sum b Q h,← ENNReal.tsum_mul_left]
  rw [coord_sum b P h] at hi
  apply tsum_congr
  intro i
  exact scalar_second D hu hb hm (coord_pred b h i) (coord_square b hf i)
    (ne_top_of_le_ne_top hi (le_tsum (fun j => ∫⁻ ω, ∫⁻ p, ‖coordTest b H j ω p‖ₑ ^ 2 ∂box S U ∂P) i))
    (read_jump D b (show Ioc 0 M ⊆ Ioi 0 from fun _ e => e.1) hk i) T

end Unified.Theory10
#print axioms Unified.Theory10.vector_second
