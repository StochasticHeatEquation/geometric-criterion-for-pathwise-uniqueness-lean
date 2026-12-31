import Unified.Theory11.StoppedAtomicScalar14
import Unified.Theory11.AtomicHilbertSelection14
import Unified.TailTransfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Tail
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.StoppedSquare
variable {Ω E ι : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] {b : HilbertBasis ι ℝ E}

omit m in
/-- Exact Parseval identity with nonnegative extended-real squares. -/
theorem parseval_e (b : HilbertBasis ι ℝ E) (x : E) :
    ‖x‖ₑ ^ (2:ℕ) = ∑' i, ‖Inner.inner ℝ (b i) x‖ₑ ^ (2:ℕ) := by
  have hh : HasSum (fun i => (Inner.inner ℝ (b i) x)^2) (‖x‖^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using b.hasSum_norm_inner_sq x
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← hh.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hh.summable]
  congr 1
  funext i
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {Q : ℝ≥0 → Ω → E}
    {g : ι → Ω × Point → ℝ} {T : ℝ≥0}

theorem peak_sq_eq (Q : ℝ≥0 → Ω → E) (T : ℝ≥0) (ω : Ω) :
    peak (size Q) T ω ^ (2:ℕ) = ⨆ t ≤ T, ‖Q t ω‖ₑ ^ (2:ℕ) := by
  unfold peak size
  have he : (⨆ t : ℝ≥0, ⨆ (_ : t ≤ T), ‖Q t ω‖ₑ) ^ (2:ℝ) =
      ⨆ t : ℝ≥0, ⨆ (_ : t ≤ T), ‖Q t ω‖ₑ ^ (2:ℝ) := by
    simp only [ENNReal.iSup_rpow_of_pos (by norm_num : (0:ℝ) < 2)]
  simpa only [ENNReal.rpow_ofNat] using he

/-- Genuine strong Hilbert Doob bound obtained by summing the exact scalar
isometries and maximal inequalities of the same driving marked random measure. -/
theorem hilbert_peak_square (ha : Adapted F Q)
    (hc : ∀ i ω, IsCadlag (fun t => Inner.inner ℝ (b i) (Q t ω)))
    (hi : ∀ i, IsIntegral D (fun ω p => g i (ω,p))
      (fun t ω => Inner.inner ℝ (b i) (Q t ω)))
    (hp : ∀ i, MarkedPredictable F (g i)) (hf : ∀ i, MemLp (g i) 2 (P.prod (intensity a)))
    (hs : ∀ i z, z.2.1 = 0 ∨ T < z.2.1 → g i z = 0) :
    (∫⁻ ω, peak (size Q) T ω ^ (2:ℕ) ∂P) ≤
      4 * ∫⁻ ω, ‖Q T ω‖ₑ ^ (2:ℕ) ∂P := by
  let c : ι → ℝ≥0 → Ω → ℝ := fun i t ω => Inner.inner ℝ (b i) (Q t ω)
  have had (i : ι) : Adapted F (c i) := by
    intro t
    let _ : MeasurableSpace Ω := F t
    exact (continuous_const.inner continuous_id).measurable.comp (ha t)
  have hm (i : ι) : Measurable (fun ω => peak (size (c i)) T ω ^ (2:ℕ)) :=
    (peak_meas_cadlag (had i) (hc i) T).pow_const 2
  have hterm (i : ι) : Measurable (fun ω => ‖c i T ω‖ₑ ^ (2:ℕ)) :=
    (((had i T).mono (F.le T) le_rfl).eNorm.pow_const 2)
  have hbound (i : ι) : (∫⁻ ω, peak (size (c i)) T ω ^ (2:ℕ) ∂P) ≤
      4 * (∫⁻ ω, ‖c i T ω‖ₑ ^ (2:ℕ) ∂P) := by
    rw [terminal_square (hi i) (hp i) (hf i) T (hs i)]
    exact peak_square (hi i) (hp i) (hf i) (ae_of_all _ (hc i)) T
  calc
    _ ≤ ∫⁻ ω, ∑' i, peak (size (c i)) T ω ^ (2:ℕ) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [peak_sq_eq]
      apply iSup₂_le
      intro t ht
      rw [parseval_e b]
      apply ENNReal.tsum_le_tsum
      intro i
      change ‖c i t ω‖ₑ ^ (2:ℕ) ≤ peak (size (c i)) T ω ^ (2:ℕ)
      exact pow_le_pow_left' (show ‖c i t ω‖ₑ ≤ peak (size (c i)) T ω from
        le_iSup₂_of_le t ht le_rfl) 2
    _ = ∑' i, ∫⁻ ω, peak (size (c i)) T ω ^ (2:ℕ) ∂P :=
      lintegral_tsum (fun i => (hm i).aemeasurable)
    _ ≤ ∑' i, 4 * ∫⁻ ω, ‖c i T ω‖ₑ ^ (2:ℕ) ∂P :=
      ENNReal.tsum_le_tsum hbound
    _ = _ := by
      rw [ENNReal.tsum_mul_left,← lintegral_tsum (fun i => (hterm i).aemeasurable)]
      congr 1
      exact lintegral_congr (fun ω => (parseval_e b (Q T ω)).symm)

/-- Exact expected terminal energy, not a substitute bound up to a factor. -/
theorem hilbert_terminal_square
    (hi : ∀ i, IsIntegral D (fun ω p => g i (ω,p))
      (fun t ω => Inner.inner ℝ (b i) (Q t ω)))
    (hp : ∀ i, MarkedPredictable F (g i)) (hf : ∀ i, MemLp (g i) 2 (P.prod (intensity a)))
    (ha : Adapted F Q)
    (hs : ∀ i z, z.2.1 = 0 ∨ T < z.2.1 → g i z = 0) :
    (∫⁻ ω, ‖Q T ω‖ₑ ^ (2:ℕ) ∂P) =
      ∫⁻ z, ∑' i, ‖g i z‖ₑ ^ (2:ℕ) ∂P.prod (intensity a) := by
  simp_rw [parseval_e b (Q T _)]
  rw [lintegral_tsum,lintegral_tsum]
  · exact tsum_congr fun i => terminal_square (hi i) (hp i) (hf i) T (hs i)
  · exact fun i => ((hf i).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2)
  · intro i
    exact (((continuous_const.inner continuous_id).measurable.comp ((ha T).mono (F.le T) le_rfl)).eNorm.pow_const 2).aemeasurable

end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.parseval_e
#print axioms SHEG14.StoppedSquare.peak_sq_eq
#print axioms SHEG14.StoppedSquare.hilbert_peak_square
#print axioms SHEG14.StoppedSquare.hilbert_terminal_square
