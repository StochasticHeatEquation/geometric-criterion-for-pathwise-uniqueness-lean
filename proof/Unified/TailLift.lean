import Unified.TailResidual
import Unified.TailTransfer
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (b : HilbertBasis ι ℝ E) {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P]

theorem lift_coords (h : Pred F H) (ha : 0 < a) (hf : ∀ᵐ ω ∂P, clock a r T H ω ≠ ∞)
    (c : ι → ℝ≥0 → Ω → ℝ) (had : ∀ i, Adapted F (c i))
    (hc : ∀ i ω, IsCadlag (fun t => c i t ω))
    {C : ℝ≥0∞} (hC : C ≠ ∞) {L : ℝ → ℝ≥0∞} (hL : ∀ ε > 0, L ε ≠ 0)
    (ht : ∀ u : Finset ι, ∀ t : ℝ≥0, ∀ ε > 0,
      P {ω | ∃ s ≤ t, ε^2 < ∑ i ∈ u, (c i s ω)^2} ≤ C *
        ∫⁻ ω, min 1 (clock a r T (project b u H) ω / L ε) ∂P) :
    ∃ M : ℝ≥0 → Ω → E, Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      (∀ᵐ ω ∂P, ∀ i t, inner ℝ (b i) (M t ω) = c i t ω) ∧
      ((∀ i ω, Continuous (fun t => c i t ω)) → ∀ ω, Continuous (fun t => M t ω)) := by
  apply reconstruct b c had hc
  intro t ε hε δ hδ
  obtain ⟨v,hv⟩ := ((rem_small b h ha hf hC (hL ε hε)).eventually (gt_mem_nhds hδ)).exists
  refine ⟨v,fun u hu => (ht u t ε hε).trans (le_trans ?_ (le_of_lt hv))⟩
  apply mul_le_mul_right
  apply lintegral_mono
  intro ω
  exact min_le_min le_rfl (ENNReal.div_le_div_right
    (clock_mono ha.le (project_disjoint b hu) r T ω) _)

variable {M : ℝ≥0 → Ω → E} {c : ι → ℝ≥0 → Ω → ℝ}

theorem zero_of_coords (he : ∀ᵐ ω ∂P, ∀ i t, inner ℝ (b i) (M t ω) = c i t ω)
    (hz : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ r, c i t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ r, M t ω = 0 := by
  filter_upwards [he,ae_all_iff.mpr hz] with ω hw hω t ht
  apply b.repr.injective
  ext i
  simp [HilbertBasis.repr_apply_apply,hw,hω i t ht]

def maximum (r T : ℝ≥0) (M : ℝ≥0 → Ω → E) (ω : Ω) :=
  ⨆ s ∈ Icc (r:ℝ) T, ‖M s.toNNReal ω - M r ω‖ₑ

omit [Countable ι] in
theorem maximum_eq (hz : ∀ᵐ ω ∂P, ∀ t ≤ r, M t ω = 0) (T : ℝ≥0) :
    maximum r T M =ᵐ[P] peak (size M) T := by
  filter_upwards [hz] with ω hw
  simp only [maximum,hw r le_rfl,sub_zero,peak,size]
  apply le_antisymm
  · exact iSup₂_le fun s hs => le_iSup₂_of_le _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl
  · refine iSup₂_le fun s hs => ?_
    rcases le_total s r with h|h
    · simp [hw s h]
    · exact le_iSup₂_of_le (s:ℝ) ⟨h,hs⟩ (by simp)

end Unified.Tail
