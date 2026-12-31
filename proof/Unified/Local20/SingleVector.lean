import Unified.Local20.SingleIso
import Unified.Local20.SingleFixed

/-! Parseval transfers the scalar isometry to a discounted Hilbert
output, without changing the driver or its filtration. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
  {G : ℝ≥0 → Ω → ℝ → Hilbert} {Z : ℝ≥0 → Ω → Hilbert}

def square (P : Measure Ω) (G : ℝ≥0 → Ω → ℝ → Hilbert) :=
  ∫⁻ ω, ∫⁻ y : Plane, ‖G y.1.toNNReal ω y.2‖ₑ ^ 2 ∂slab ∂P

def Scalar (D : MarkedPRM a P F) (S : Set ℝ) (G : ℝ≥0 → Ω → ℝ → Hilbert)
    (Z : ℝ≥0 → Ω → Hilbert) :=
  ∀ x : Hilbert, Compensated D (part S (fun s ω y => ⟪x,G s ω y⟫_ℝ))
    (fun t ω => ⟪x,Z t ω⟫_ℝ)

omit [Countable ι] in
theorem parseval (x : Hilbert) : ‖x‖ₑ ^ 2 = ∑' i, ‖⟪e i,x⟫_ℝ‖ₑ ^ 2 := by
  have hp := e.hasSum_norm_inner_sq x
  have he := congrArg ENNReal.ofReal hp.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable] at he
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using he.symm

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem factor_total {f : ℝ≥0 → Ω → ℝ → ℝ} (p : PredictableField F f)
    (hs : MeasurableSet S) (hp : S ⊆ Ioi 0) (hv : variance a S ≠ ∞) :
    (∫⁻ z, ‖part S f z‖ₑ ^ 2 ∂P.prod (intensity a)) =
      variance a S * ∫⁻ ω, ∫⁻ y, ‖Cap.view f ω y‖ₑ ^ 2 ∂slab ∂P := by
  have hm : MarkedPredictable F (part S f) :=
    markedSlice_pred (H := fun ω s y => f s ω y) p (region_meas hs) 0 1
  rw [lintegral_prod _ (hm.measurable.eNorm.pow_const (2:ℕ)).aemeasurable,
    ← lintegral_const_mul' _ _ hv]
  exact lintegral_congr (part_factor (G := f) p hs hp a hv)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem series (P : Measure Ω) (f : ι → Ω × Plane → ℝ≥0∞)
    (hm : ∀ i, Measurable (f i)) :
    (∫⁻ ω, ∫⁻ y, ∑' i, f i (ω,y) ∂slab ∂P) =
      ∑' i, ∫⁻ ω, ∫⁻ y, f i (ω,y) ∂slab ∂P := by
  have hx (i) : Measurable (fun ω => ∫⁻ y, f i (ω,y) ∂slab) :=
    (hm i).lintegral_prod_right'
  rw [← lintegral_tsum (fun i => (hx i).aemeasurable)]
  apply lintegral_congr
  intro ω
  have hh (i : ι) : Measurable (fun y : Plane => f i (ω,y)) := (hm i).comp measurable_prodMk_left
  exact lintegral_tsum (fun i => (hh i).aemeasurable)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem expand (p : Tail.Pred F G) (P : Measure Ω) :
    square P G = ∑' i, ∫⁻ ω, ∫⁻ y, ‖Cap.view (Tail.component e G i) ω y‖ₑ ^ 2 ∂slab ∂P := by
  simp only [Cap.view,Couple.Lip.slice,Tail.component]
  let f := fun i (z : Ω × Plane) => ‖⟪e i,G z.2.1.toNNReal z.1 z.2.2⟫_ℝ‖ₑ ^ 2
  have hq (i) : Measurable (f i) := by
    have hc : Measurable (fun x : Hilbert => ⟪e i,x⟫_ℝ) := by fun_prop
    exact (hc.comp p.meas).eNorm.pow_const (2:ℕ)
  refine Eq.trans ?_ (series P f hq)
  unfold square
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro y
  exact parseval e (G y.1.toNNReal ω y.2)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem slice_power (p : Tail.Pred F G) (hs : MeasurableSet S) (hp : S ⊆ Ioi 0)
    (hv : variance a S ≠ ∞) :
    variance a S * square P G =
      ∑' i, ∫⁻ z, ‖part S (Tail.component e G i) z‖ₑ ^ 2 ∂P.prod (intensity a) := by
  rw [expand e p P,← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (factor_total (P := P) (Tail.component_pred e p i) hs hp hv).symm

set_option maxHeartbeats 900000 in
omit [F.IsRightContinuous] in
include e in
theorem vector_iso (p : Tail.Pred F G) (hs : MeasurableSet S) (hp : S ⊆ Ioi 0)
    (hv : variance a S ≠ ∞) (hf : square P G ≠ ∞)
    (hz : Measurable (Z 1)) (j : Scalar D S G Z) :
    (∫⁻ ω, ‖Z 1 ω‖ₑ ^ 2 ∂P) = variance a S * square P G := by
  have hi := ENNReal.mul_ne_top hv hf
  have hc (i : ι) : Measurable (fun ω => ‖⟪e i,Z 1 ω⟫_ℝ‖ₑ ^ 2) :=
    ((show Continuous (fun x : Hilbert => ⟪e i,x⟫_ℝ) by fun_prop).measurable.comp hz).eNorm.pow_const (2:ℕ)
  refine (lintegral_congr (μ := P) (fun ω => parseval e (Z 1 ω))).trans ?_
  rw [lintegral_tsum (fun i => (hc i).aemeasurable)]
  rw [slice_power e p hs hp hv] at hi ⊢
  apply tsum_congr
  intro i
  exact iso (g := part S (Tail.component e G i)) (I := fun t ω => ⟪e i,Z t ω⟫_ℝ)
    (j (e i)) (part_time S (Tail.component e G i))
    (ne_top_of_le_ne_top hi (le_tsum (fun l =>
      ∫⁻ z, ‖part S (Tail.component e G l) z‖ₑ ^ 2 ∂P.prod (intensity a)) i))

variable {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
  {H : ℝ≥0 → Ω → ℝ → Conv.Space} {L : ℝ≥0 → Ω → Conv.Space}

theorem scalar_discount (η : ℝ≥0) (p : Tail.Pred F H) (hs : MeasurableSet S)
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 H ω ≠ ∞)
    (j : Tail.Jump d D H 0 1 (region S) L) :
    Scalar D S (fun s ω y => discount η (H s ω y)) (fun t ω => discount η (L t ω)) := by
  intro x
  have h := j.scalarize p (region_meas hs) hf ((discount η).adjoint x)
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  exact h

end Unified.Local20.Single
