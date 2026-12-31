import Unified.ConvStableLinear

/-! Every continuous scalar read of a Hilbert-valued jump integral is
the scalar compensation of the corresponding driver. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Tail
open Unified.Stable
variable {Ω E ι : Type*} [m : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {b : HilbertBasis ι ℝ E} {r T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {α : Index} {D : MarkedPRM α P F} {S : Set Point}

private def readSlice (H : ℝ≥0 → Ω → ℝ → E) (r T : ℝ≥0) (S : Set Point) (x : E) :=
  markedSlice (fun ω s y ↦ ⟪x,H s ω y⟫_ℝ) r T S

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem Jump.span_read (j : Jump b D H r T S M) (x : E)
    (hx : x ∈ Submodule.span ℝ (range b)) :
    Compensated D (readSlice H r T S x) (fun t ω ↦ ⟪x,M t ω⟫_ℝ) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact j.2.2 i
  | zero =>
    have he : readSlice H r T S 0 = 0 := by
      ext z
      simp [readSlice,markedSlice]
    rw [he]
    simpa [Pi.zero_def] using Compensated.zero D
  | add x y _ _ hx hy =>
    have he : readSlice H r T S (x+y) = readSlice H r T S x + readSlice H r T S y := by
      ext z
      by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T <;>
        simp [readSlice,markedSlice,hz,inner_add_left,add_mul]
    rw [he]
    simp only [inner_add_left]
    exact hx.add hy
  | smul c y _ hy =>
    have he : readSlice H r T S (c • y) = fun z ↦ c * readSlice H r T S y z := by
      ext z
      by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T <;>
        simp [readSlice,markedSlice,hz,real_inner_smul_left,mul_assoc]
    rw [he]
    simp only [real_inner_smul_left]
    exact hy.mul c

omit m [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem read_le {x : E} {B : ℝ} (hx : ‖x‖ ≤ B) (z : Ω × Point) :
    |readSlice H r T S x z| ≤
      |B * markedSlice (fun ω s y ↦ ‖H s ω y‖) r T S z| := by
  by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T
  · simp only [readSlice,markedSlice,indicator_of_mem hz,abs_mul,
      abs_of_nonneg (norm_nonneg _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _))) (abs_nonneg _)
  · simp [readSlice,markedSlice,hz]

theorem Jump.scalarize (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hf : ∀ᵐ ω ∂P, clock α.val r T H ω ≠ ∞) (x : E) :
    Compensated D (markedSlice (fun ω s y ↦ ⟪x,H s ω y⟫_ℝ) r T S)
      (fun t ω ↦ ⟪x,M t ω⟫_ℝ) := by
  have hn : Pred F (fun s ω y ↦ ‖H s ω y‖) := h.comp (f := norm) continuous_norm.measurable
  have he : LocalCost α P (markedSlice (fun ω s y ↦ ‖H s ω y‖) r T S) := by
    apply localCost_slice (H := fun ω s y ↦ ‖H s ω y‖) hn S
    filter_upwards [hf] with ω hw
    rw [amplitudeClock_eq]
    simpa only [clock,eNorm_norm] using lt_top_iff_ne_top.mpr hw
  have hp : MarkedPredictable F (readSlice H r T S x) :=
    markedSlice_pred (H := fun ω s y ↦ ⟪x,H s ω y⟫_ℝ)
      (h.comp (f := fun y ↦ ⟪x,y⟫_ℝ) (by fun_prop)) hS r T
  have hc : LocalCost α P (readSlice H r T S x) := by
    intro t
    filter_upwards [he.mul ‖x‖ t] with ω hw
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hw
    have hb := ENNReal.ofReal_le_ofReal
      (read_le (H := H) (r := r) (T := T) (S := S) (le_refl ‖x‖) (ω,p))
    simp only [cost,Real.eNorm_eq_ofReal_abs]
    exact min_le_min (pow_le_pow_left₀ zero_le hb 2) hb
  have hd : x ∈ closure (Submodule.span ℝ (range b) : Set E) := by
    rw [← Submodule.topologicalClosure_coe,b.dense_span]
    exact Submodule.mem_top
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp hd
  obtain ⟨B,hB⟩ := hl.norm.bddAbove_range
  have ht (z : Ω × Point) : Tendsto (fun n ↦ readSlice H r T S (v n) z) atTop
      (𝓝 (readSlice H r T S x z)) := by
    by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc r T
    · simp only [readSlice,markedSlice,indicator_of_mem hz]
      exact (hl.inner tendsto_const_nhds).mul tendsto_const_nhds
    · simp [readSlice,markedSlice,hz]
  obtain ⟨J,hj,_,_,hjc⟩ := (D.exists_compensated_iff hp).mpr hc
  have heq (t : ℝ≥0) : J t =ᵐ[P] fun ω ↦ ⟪x,M t ω⟫_ℝ := by
    have hu := Compensated.dominated (fun n ↦ j.span_read _ (hv n)) hj (he.mul B)
      (fun n z ↦ read_le (hB (mem_range_self n)) z) ht t
    obtain ⟨k,hk,hw⟩ := hu.exists_seq_tendsto_ae
    filter_upwards [hw] with ω hω
    exact tendsto_nhds_unique hω ((hl.comp hk.tendsto_atTop).inner tendsto_const_nhds)
  refine IsIntegral.compensated (g := readSlice H r T S x)
    (hj.isIntegral.congr_path (cadlag_indistinguishable (ae_of_all _ hjc) ?_ heq)) hp hc
  exact ae_of_all _ fun ω ↦ (j.2.1 ω).continuous_comp
    (show Continuous (fun y ↦ ⟪x,y⟫_ℝ) by fun_prop)

theorem Jump.changeBasis {κ : Type*} (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) (hf : ∀ᵐ ω ∂P, clock α.val r T H ω ≠ ∞)
    (b' : HilbertBasis κ ℝ E) : Jump b' D H r T S M :=
  ⟨j.1,j.2.1,fun i ↦ j.scalarize h hS hf (b' i)⟩

end Unified.Tail
#print axioms Unified.Tail.Jump.scalarize
#print axioms Unified.Tail.Jump.changeBasis
