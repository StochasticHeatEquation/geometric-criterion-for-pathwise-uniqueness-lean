import Unified.LinearInputs16.MarkRankTail
import Unified.Group16Stop.LinearStopWholeJump

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.MarkScalarActual
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop Unified.Stable
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {a : Stable.Index} {S : Set Point} {V : Set ℝ}
    {G H : Input Ω} {f : ScalarField Ω}
    (N : MarkedPRM a P F) (hS : MeasurableSet S) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)

include hS hv hv2 hSV

set_option maxHeartbeats 1200000 in
/-- Construct the actual Hilbert-valued compensated martingale on the
original N from only pathwise L² and finite retained mark variance.
All coordinates and times are identified on one full-probability event. -/
theorem jump_exists_square (h : InputL2 P F T G) :
    ∃ M, Tail.Jump Conv.basis N G 0 T S M := by
  classical
  let c := fun i : Conv.indices => scalar N hS hv hv2 hSV T (coord (Conv.basis i) G)
  have hs (i : Conv.indices) := scalar_spec N hS hv hv2 hSV (h.coord_mem (Conv.basis i))
  have ht (u : Finset Conv.indices) (t : ℝ≥0) (l : ℝ) (hl : 0 < l) :
      P {ω | ∃ s ≤ t, l^2 < ∑ i ∈ u, (c i s ω)^2} ≤
        (400 * max 1 (variance a V)) *
          ∫⁻ ω, min 1 (Tail.clock 2 0 T (Tail.project Conv.basis u G) ω /
            ENNReal.ofReal ((l/2)^2)) ∂P := by
    let ff : u → ScalarField Ω := fun i => coord (Conv.basis i.val) G
    let ii : u → ℝ≥0 → Ω → ℝ := fun i => c i.val
    have hp (i : u) : PredictableField F (ff i) := (h.coord_mem (Conv.basis i.val)).pred
    have hi (i : u) : Compensated N (source S T (ff i)) (ii i) := (hs i.val).1
    have he (s : ℝ≥0) (ω : Ω) (y : ℝ) :
        Real.sqrt (∑ i : u, (ff i s ω y)^2) = ‖Tail.project Conv.basis u G s ω y‖ := by
      change Real.sqrt (∑ i : u, ⟪Conv.basis i.val,G s ω y⟫ ^ 2) = _
      rw [← Real.sqrt_sq (norm_nonneg (Tail.project Conv.basis u G s ω y)),
        Tail.project_sq]
      exact congrArg Real.sqrt (Finset.sum_finset_coe (fun i => ⟪Conv.basis i,G s ω y⟫ ^ 2) u)
    have hh := finite_mark_tail ff ii hp hi hv hv2 hSV t hl
    have eqsum (s : ℝ≥0) (ω : Ω) : (∑ i : u, (ii i s ω)^2) = ∑ i ∈ u, (c i s ω)^2 :=
      Finset.sum_finset_coe (fun i => (c i s ω)^2) u
    simp only [eqsum, Tail.clock, he, eNorm_norm] at hh
    exact hh
  have hC : (400 * max 1 (variance a V) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (max_lt ENNReal.one_lt_top (lt_top_iff_ne_top.mpr hv2)).ne
  have hL (l : ℝ) (hl : 0 < l) : ENNReal.ofReal ((l/2)^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨M,hm,hc,he,_⟩ := Tail.lift_coords Conv.basis h.pred
    (by norm_num : (0:ℝ) < 2) h.clock_two c
    (fun i => (hs i).2.1) (fun i => (hs i).2.2.2) hC hL ht
  refine ⟨M,hm,hc,fun i => ?_⟩
  exact (IsIntegral.congr_path (hs i).1.isIntegral (he.mono fun ω hw t => (hw i t).symm)).compensated
    (hs i).1.predictable (hs i).1.localCost

open Classical in
def vector (T : ℝ≥0) (G : Input Ω) : ℝ≥0 → Ω → Space :=
  if h : InputL2 P F T G then (jump_exists_square N hS hv hv2 hSV h).choose else 0

theorem vector_spec (h : InputL2 P F T G) :
    Tail.Jump Conv.basis N G 0 T S (vector N hS hv hv2 hSV T G) := by
  rw [vector,dif_pos h]
  exact (jump_exists_square N hS hv hv2 hSV h).choose_spec

/-- All deterministic Hilbert reads, including vectors outside the chosen
basis, equal the actual scalar integral of the same original driver. -/
theorem vector_test (h : InputL2 P F T G) (x : Space) :
    ∀ᵐ ω ∂P, ∀ t, ⟪x,vector N hS hv hv2 hSV T G t ω⟫ =
      scalar N hS hv hv2 hSV T (coord x G) t ω := by
  have hj := markedRead_of_jump_square (vector_spec N hS hv hv2 hSV h) h hS hv hv2 hSV
  exact (hj x).unique (scalar_spec N hS hv hv2 hSV (h.coord_mem x)).1

theorem vector_sub (h : InputL2 P F T G) (k : InputL2 P F T H) :
    ∀ᵐ ω ∂P, ∀ t, vector N hS hv hv2 hSV T (G-H) t ω =
      vector N hS hv hv2 hSV T G t ω - vector N hS hv hv2 hSV T H t ω := by
  have hd : InputL2 P F T (G-H) := by
    refine ⟨h.pred.sub k.pred,?_⟩
    filter_upwards [h.mem,k.mem] with ω hw hv using hw.sub hv
  have hje (i : Conv.indices) :
      Compensated N (source S T (coord (Conv.basis i) (G-H)))
        (fun t ω => ⟪Conv.basis i,vector N hS hv hv2 hSV T G t ω -
          vector N hS hv hv2 hSV T H t ω⟫) := by
    have he : source S T (coord (Conv.basis i) (G-H)) =
        source S T (coord (Conv.basis i) G) - source S T (coord (Conv.basis i) H) := by
      funext z
      by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
      · simp [source,markedSlice,hz,coord,inner_sub_right,sub_mul]
      · simp [source,markedSlice,hz]
    rw [he]
    simp only [inner_sub_right]
    exact ((vector_spec N hS hv hv2 hSV h).2.2 i).sub ((vector_spec N hS hv hv2 hSV k).2.2 i)
  have hEq (i : Conv.indices) := ((vector_spec N hS hv hv2 hSV hd).2.2 i).unique (hje i)
  filter_upwards [ae_all_iff.mpr hEq] with ω hw t
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i t]

set_option maxHeartbeats 1200000 in
theorem vector_bound (h : InputL2 P F T G)
    (hf : (∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞) :
    (∫⁻ ω, ‖vector N hS hv hv2 hSV T G T ω‖ₑ ^ 2 ∂P) ≤
      variance a V * ∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hp : Measurable (vector N hS hv hv2 hSV T G T) :=
    ((vector_spec N hS hv hv2 hSV h).1 T).mono (F.le _) le_rfl
  have hc (i : Conv.indices) : Measurable (fun ω => ‖⟪Conv.basis i,vector N hS hv hv2 hSV T G T ω⟫‖ₑ ^ 2) :=
    ((show Continuous (fun v : Space => ⟪Conv.basis i,v⟫) by fun_prop).measurable.comp hp).eNorm.pow_const _
  have hm (i : Conv.indices) : Measurable (fun z : Ω × Plane =>
      ‖slice (coord (Conv.basis i) G) z.1 z.2‖ₑ ^ 2) :=
    (Tail.Pred.meas (H:=coord (Conv.basis i) G) (h.coord_mem _).pred).eNorm.pow_const _
  have hz (i : Conv.indices) : Measurable (fun ω =>
      ∫⁻ p, ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) :=
    (hm i).lintegral_prod_right'
  have hs : (∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) =
      ∑' i, ∫⁻ ω, ∫⁻ p, ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
    rw [← lintegral_tsum (fun i => (hz i).aemeasurable)]
    apply lintegral_congr
    intro ω
    have hm' (i : Conv.indices) : Measurable (fun p =>
        ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2) := (slice_meas (show Tail.Pred F (coord (Conv.basis i) G) from
          (h.coord_mem _).pred) ω).eNorm.pow_const _
    rw [← lintegral_tsum (fun i => (hm' i).aemeasurable)]
    exact lintegral_congr fun p => Theory10.parseval_en Conv.basis (slice G ω p)
  refine (lintegral_congr (μ:=P) (fun ω =>
    Theory10.parseval_en Conv.basis (vector N hS hv hv2 hSV T G T ω))).le.trans ?_
  rw [lintegral_tsum (fun i => (hc i).aemeasurable),hs,← ENNReal.tsum_mul_left]
  rw [hs] at hf
  apply ENNReal.tsum_le_tsum
  intro i
  have hfin : (∫⁻ ω, ∫⁻ p, ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2
      ∂Clock.spaceTime T ∂P) ≠ ∞ := ne_top_of_le_ne_top hf (le_tsum (fun j => ∫⁻ ω, ∫⁻ p, ‖slice (coord (Conv.basis j) G) ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) i)
  refine (le_of_eq (lintegral_congr_ae ?_)).trans
    (scalar_finite_bound N hS hv hv2 hSV (h.coord_mem (Conv.basis i)) hfin)
  filter_upwards [vector_test N hS hv hv2 hSV h (Conv.basis i)] with ω hw
  rw [hw T]

/-- No supplied integral or prior Hilbert path. This construction is from
the given MarkedPRM and finite retained second moment only. -/
def integral (T : ℝ≥0) : Integral P F T where
  vector := vector N hS hv hv2 hSV T
  scalar := scalar N hS hv hv2 hSV T
  a := (variance a V).toNNReal
  variance := by
    intro G h hf
    simpa only [ENNReal.coe_toNNReal hv2] using vector_bound N hS hv hv2 hSV h hf
  scalar_variance := by
    intro g h hf
    simpa only [ENNReal.coe_toNNReal hv2] using scalar_finite_bound N hS hv hv2 hSV h hf
  sub _ _ h k := (vector_sub N hS hv hv2 hSV h k).mono fun ω hw => hw T
  test _ h x := (vector_test N hS hv hv2 hSV h x).mono fun ω hw => hw T
  stop _ h _ hs ht := scalar_stopped N hS hv hv2 hSV h hs ht

theorem spec (T : ℝ≥0) : MarkScalar (integral N hS hv hv2 hSV T) N S :=
  fun f h => (scalar_spec N hS hv hv2 hSV h).1

theorem integral_variance (T : ℝ≥0) :
    ((integral N hS hv hv2 hSV T).a : ℝ≥0∞) = variance a V :=
  ENNReal.coe_toNNReal hv2

end Unified.LinearInputs16.MarkScalarActual

#print axioms Unified.LinearInputs16.MarkScalarActual.jump_exists_square
#print axioms Unified.LinearInputs16.MarkScalarActual.vector_spec
#print axioms Unified.LinearInputs16.MarkScalarActual.vector_test
#print axioms Unified.LinearInputs16.MarkScalarActual.vector_sub
#print axioms Unified.LinearInputs16.MarkScalarActual.vector_bound
#print axioms Unified.LinearInputs16.MarkScalarActual.integral
#print axioms Unified.LinearInputs16.MarkScalarActual.spec
#print axioms Unified.LinearInputs16.MarkScalarActual.integral_variance
