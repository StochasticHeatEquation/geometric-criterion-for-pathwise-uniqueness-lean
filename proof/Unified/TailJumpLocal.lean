import Unified.TailJump

/-! Consistency on deterministic subintervals and conditional estimates for
increments of the original Hilbert-valued compensated process. -/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Tail
open Unified.Stable
variable {Ω E : Type*} [NormedAddCommGroup E]

theorem cadlag_min {f : ℝ≥0 → E} (hf : IsCadlag f) (r : ℝ≥0) :
    IsCadlag (fun t ↦ f (min r t)) := by
  constructor
  · intro t
    change Tendsto (fun s ↦ f (min r s)) (𝓝[>] t) (𝓝 (f (min r t)))
    rcases lt_or_ge t r with ht | ht
    · rw [min_eq_right ht.le]
      refine (hf.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [(gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
      rw [min_eq_right hs.le]
    · rw [min_eq_left ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left (ht.trans (le_of_lt hs))]
  · intro t
    rcases lt_or_ge r t with ht | ht
    · refine ⟨f r,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
      rw [min_eq_left hs.le]
    · obtain ⟨x,hx⟩ := hf.tendsto_nhdsLT t
      refine ⟨x,hx.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_right ((le_of_lt hs).trans ht)]

theorem maximum_after (M : ℝ≥0 → Ω → E) (r T : ℝ≥0) :
    maximum r T (fun t ω ↦ M t ω - M (min r t) ω) = maximum r T M := by
  ext ω
  unfold maximum
  apply iSup_congr
  intro s
  apply iSup_congr
  intro hs
  have hr : r ≤ s.toNNReal :=
    (Real.le_toNNReal_iff_coe_le (r.val_nonneg.trans hs.1)).mpr hs.1
  simp only [min_eq_left hr,min_self,sub_self,sub_zero]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {b : HilbertBasis ι ℝ E} {r T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ → E}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {D : MarkedPRM α P F} {S : Set Point} {M : ℝ≥0 → Ω → E}
  {G : Set Ω}

omit [CompleteSpace E] in
theorem Jump.after (j : Jump b D H 0 T S M) (r : ℝ≥0) :
    Jump b D H r T S (fun t ω ↦ M t ω - M (min r t) ω) := by
  refine ⟨fun t ↦ (j.1 t).sub ((j.1 (min r t)).mono (F.mono (min_le_right ..)) le_rfl),
    fun ω ↦ (j.2.1 ω).sub (cadlag_min (j.2.1 ω) r),fun i ↦ ?_⟩
  let K := fun ω s y ↦ component b H i s ω y
  have he : (futureSet r univ).indicator (markedSlice K 0 T S) = markedSlice K r T S := by
    ext z
    by_cases ht : r < z.2.1
    · have hp : 0 < z.2.1 := lt_of_le_of_lt bot_le ht
      by_cases hs : z.2 ∈ S <;> by_cases hT : z.2.1 ≤ T <;>
        simp [futureSet,markedSlice,ht,hp,hs,hT]
    · simp [futureSet,markedSlice,indicator,ht,mem_inter_iff,mem_preimage]
  have hh := (j.2.2 i).after r
  rw [he] at hh
  simp only [inner_sub_right]
  exact hh

variable [Countable ι]

theorem Jump.local_tail (j : Jump b D H 0 T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hG : MeasurableSet[F r] G) {l : ℝ} (hl : 0 < l) :
    P (G ∩ {ω | ENNReal.ofReal l < maximum r T M ω}) ≤ finiteConstant α *
      ∫⁻ ω in G, min 1 (clock α.val r T H ω / ENNReal.ofReal (l^α.val)) ∂P := by
  rw [← maximum_after M r T]
  exact (j.after r).stable_clock_tail h hS hG hl

theorem Jump.local_moment (j : Jump b D H 0 T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hG : MeasurableSet[F r] G) {q : ℝ} (hq : 1 ≤ q) (hqa : q < α.val) :
    (∫⁻ ω in G, maximum r T M ω ^ q ∂P) ≤
      ENNReal.ofReal (stableConst (finiteConstant α).toReal α.val q) *
        ∫⁻ ω in G, clock α.val r T H ω ^ (q/α.val) ∂P := by
  rw [← maximum_after M r T]
  exact (j.after r).moment h hS hG hq hqa

end Unified.Tail
#print axioms Unified.Tail.Jump.after
#print axioms Unified.Tail.Jump.local_tail
#print axioms Unified.Tail.Jump.local_moment
