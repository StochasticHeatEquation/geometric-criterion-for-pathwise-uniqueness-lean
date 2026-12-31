import Unified.BridgeConvergence
import Unified.BridgeAgreement
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem SimpleWindow.gated (h : SimpleWindow a F g) (T : ℝ≥0) :
    SimpleWindow a F ((gate a g T).indicator g) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨A,hA⟩ := h.support
  refine ⟨gate_pred h.pred h.finite T,⟨B,?_⟩,⟨A,?_⟩⟩
  · intro z
    by_cases hz : z ∈ gate a g T
    · rw [indicator_of_mem hz]; exact hB z
    · rw [indicator_of_notMem hz,norm_zero]; exact (norm_nonneg _).trans (hB z)
  · intro z hz
    simp [indicator,hA z hz]

namespace MarkedPRM
variable (D : MarkedPRM a P F)

theorem gate_agrees (g : Ω × Point → ℝ) {T t : ℝ≥0} {ω : Ω}
    (h : spent a g ω T ≤ 1) (ht : t ≤ T) :
    D.value ((gate a g T).indicator g) t ω = D.value g t ω := by
  have he (N : Measure Point) :
      (fun q => (gate a g T).indicator g (ω,q)) =ᵐ[N.restrict {p : Point | p.1 ≤ t}]
        (fun q => g (ω,q)) := by
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_fst measurable_const)] with p hp
    have hpT := (show p.1 ≤ t from hp).trans ht
    exact indicator_of_mem (show (ω,p) ∈ gate a g T from ⟨hpT,(spent_mono a g ω hpT).trans h⟩) _
  exact congrArg₂ (· - ·) (integral_congr_ae (he (D.N ω))) (integral_congr_ae (he (intensity a)))

theorem gate_bound (h : SimpleWindow a F g) (T : ℝ≥0) (ε : ℝ) :
    P {ω | ∃ t ≤ T, ε < |D.value g t ω|} ≤ risk a P g T +
      P {ω | ∃ t ≤ T, ε < |D.value ((gate a g T).indicator g) t ω|} := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (risk_stop h.pred a P T) le_rfl))
  rintro ω ⟨t,ht,hε⟩
  rcases lt_or_ge 1 (spent a g ω T) with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨t,ht,by rw [D.gate_agrees g hl ht]; exact hε⟩

theorem canonical_eq (g : Ω × Point → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    D.value (trunc (exhaustion a) Nat.cast g n) t ω =
      primitive a (D.N ω) (fun p => g (ω,p)) n t := by
  unfold value raw primitive
  change (∫ q in {q : Point | q.1 ≤ t}, (exhaustion a n).carrier.indicator
    (fun p => clipMark n (g (ω,p))) q ∂D.N ω) -
    (∫ q in {q : Point | q.1 ≤ t}, (exhaustion a n).carrier.indicator
    (fun p => clipMark n (g (ω,p))) q ∂intensity a) = _
  rw [integral_indicator (exhaustion a n).measurable,integral_indicator (exhaustion a n).measurable,
    Measure.restrict_restrict (exhaustion a n).measurable,Measure.restrict_restrict (exhaustion a n).measurable]
end MarkedPRM
end Unified.Stable
