import Unified.LinearInputs16.WalshLine
import Unified.Group16Stop.WholeJumpBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop Unified.Stable
open scoped Unified.Conv
namespace MarkScalarActual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {a : Stable.Index} {N : MarkedPRM a P F} {S : Set Point} {V : Set ℝ}
    {f : ScalarField Ω}

def variance (a : Stable.Index) (V : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ z in V, ‖z‖ₑ ^ 2 ∂marks a

def source (S : Set Point) (T : ℝ≥0) (f : ScalarField Ω) : Ω × Point → ℝ :=
  markedSlice (fun w s y => f s w y) 0 T S

theorem field_power_eq (hp : PredictableField F f) (ω : Ω) :
    Theory10.power T univ f ω = ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  have hx : Measurable (vecTest f ω) :=
    (vec_meas (show Tail.Pred F f from hp)).comp measurable_prodMk_left
  rw [power, box, timeSpace, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (hx.eNorm.pow_const (2 : ℕ)).aemeasurable,
    Clock.spaceTime, lintegral_prod _ ((slice_meas (show Tail.Pred F f from hp) ω).eNorm.pow_const (2 : ℕ)).aemeasurable,
    Unified.Clock.time_comap]
  simp only [slice, Real.toNNReal_coe, vecTest]

theorem source_square_bound (hp : PredictableField F f) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞) (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) (ω : Ω) :
    (∫⁻ p, ‖source S T f (ω,p)‖ₑ ^ 2 ∂intensity a) ≤
      variance a V * ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  have h : Measurable (vecTest f ω) :=
    (vec_meas (show Tail.Pred F f from hp)).comp measurable_prodMk_left
  have : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hh := mark_product_bound ((volume : Measure ℝ).comap NNReal.toReal) volume
    (marks a) hv hv2 hs T (vecTest f ω) h
  rw [← field_power_eq hp ω]
  refine le_trans ?_ hh
  apply lintegral_mono
  intro p
  by_cases hmem : p ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
  · simp only [source,markedSlice,indicator_of_mem hmem,eNorm_mul,mul_pow,eNorm_norm,vecTest,le_refl]
  · simp [source,markedSlice,hmem]

theorem source_pred (hp : PredictableField F f) (hS : MeasurableSet S) :
    MarkedPredictable F (source S T f) :=
  markedSlice_pred (H := fun w s y => f s w y) hp hS 0 T

theorem source_localCost (hf : FieldL2 P F T f) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞) (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) :
    LocalCost a P (source S T f) := by
  intro t
  filter_upwards [hf.mem] with ω hw
  have hfin : (∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≠ ∞ := by
    rw [← lp_sq hw.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hw.eLpNorm_lt_top.ne
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hv2) (lt_top_iff_ne_top.mpr hfin))
  refine le_trans ?_ (source_square_bound hf.pred hv hv2 hs ω)
  exact lintegral_mono' Measure.restrict_le_self fun p => min_le_left _ _

/-- Actual original compensated scalar integral on the same N, with no alpha
clock and no finite spatial-volume assumption. -/
theorem scalar_exists (N : MarkedPRM a P F) (hf : FieldL2 P F T f)
    (hS : MeasurableSet S) (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) :
    ∃ I, Compensated N (source S T f) I ∧ Adapted F I ∧
      Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun t => I t ω) :=
  (N.exists_compensated_iff (source_pred hf.pred hS)).mpr
    (source_localCost hf hv hv2 hs)

/-- Integrating the pathwise square bound yields the actual finite second moment. -/
theorem source_global_bound (hp : PredictableField F f) (hS : MeasurableSet S)
    (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) :
    (∫⁻ z, ‖source S T f z‖ₑ ^ 2 ∂P.prod (intensity a)) ≤
      variance a V * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  have hm : Measurable (source S T f) := (source_pred hp hS).measurable
  rw [lintegral_prod _ (hm.eNorm.pow_const (2 : ℕ)).aemeasurable,
    ← lintegral_const_mul' _ _ hv2]
  exact lintegral_mono (source_square_bound hp hv hv2 hs)

theorem source_global_square (hp : PredictableField F f) (hS : MeasurableSet S)
    (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (hf : (∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞) :
    MemLp (source S T f) 2 (P.prod (intensity a)) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (source_pred hp hS).measurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact (source_global_bound hp hS hv hv2 hs).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hv2) (lt_top_iff_ne_top.mpr hf))

theorem source_cut (S : Set Point) (T : ℝ≥0) (f : ScalarField Ω) :
    stopped (fun _ : Ω => (T : WithTop ℝ≥0)) (source S T f) = source S T f := by
  funext z
  by_cases h : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
  · have hz : z ∈ untilSet (fun _ : Ω => (T : WithTop ℝ≥0)) :=
      ⟨h.2.1,WithTop.coe_le_coe.mpr h.2.2⟩
    exact indicator_of_mem hz _
  · have hzero : source S T f z = 0 := by
      exact indicator_of_notMem h (fun p : Point => f p.1 z.1 p.2.1 * max p.2.2 0)
    change (untilSet (fun _ : Ω => (T : WithTop ℝ≥0))).indicator (source S T f) z =
      source S T f z
    by_cases hz : z ∈ untilSet (fun _ : Ω => (T : WithTop ℝ≥0))
    · exact indicator_of_mem hz _
    · exact (indicator_of_notMem hz _).trans hzero.symm

/-- The scalar bound holds for any chosen actual compensated version of
the same original restricted driver. -/
theorem scalar_bound {I : ℝ≥0 → Ω → ℝ} (hi : Compensated N (source S T f) I)
    (hf : FieldL2 P F T f) (hS : MeasurableSet S) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞) (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (hfin : (∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞) :
    (∫⁻ ω, ‖I T ω‖ₑ ^ 2 ∂P) ≤
      variance a V * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  let g := source S T f
  have hp : MarkedPredictable F g := source_pred hf.pred hS
  have hg : MemLp g 2 (P.prod (intensity a)) :=
    source_global_square hf.pred hS hv hv2 hs hfin
  have hL : Nonempty (Localization a P F g) := by
    apply Localization.nonempty_of_finite_on_horizon hp
    intro t
    filter_upwards [hf.mem] with ω hw
    have hfin' : (∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≠ ∞ := by
      rw [← lp_sq hw.aestronglyMeasurable]
      exact ENNReal.pow_ne_top hw.eLpNorm_lt_top.ne
    refine lt_of_le_of_lt ((lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (source_square_bound hf.pred hv hv2 hs ω)) ?_
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hv2) (lt_top_iff_ne_top.mpr hfin')
  let L := Classical.choice hL
  have he : I T =ᵐ[P] N.predictableIntegral hp hg := by
    refine (hi.isIntegral.localized_eq hp L T).trans ((N.localized_of_square hp L hg T).trans ?_)
    have e := N.process_ae hp hg T
    have hcut : stopped (fun _ : Ω => (T : WithTop ℝ≥0)) g = g := source_cut S T f
    rw [N.integral_congr _ _ hp hg (EventuallyEq.of_eq hcut)] at e
    exact e
  calc
    _ = ∫⁻ w, ‖N.predictableIntegral hp hg w‖ₑ ^ 2 ∂P :=
      lintegral_congr_ae (he.mono fun _ h => by rw [h])
    _ = ENNReal.ofReal (∫ w, N.predictableIntegral hp hg w ^ 2 ∂P) :=
      sq_lintegral (Lp.memLp _).integrable_sq
    _ = ∫⁻ z, ‖g z‖ₑ ^ 2 ∂P.prod (intensity a) := by
      rw [N.predictable_isometry hp hg, ← sq_lintegral hg.integrable_sq]
    _ ≤ _ := source_global_bound hf.pred hS hv hv2 hs

end MarkScalarActual
end Unified.LinearInputs16

#print axioms Unified.LinearInputs16.MarkScalarActual.field_power_eq
#print axioms Unified.LinearInputs16.MarkScalarActual.source_square_bound
#print axioms Unified.LinearInputs16.MarkScalarActual.source_pred
#print axioms Unified.LinearInputs16.MarkScalarActual.source_localCost
#print axioms Unified.LinearInputs16.MarkScalarActual.scalar_exists

#print axioms Unified.LinearInputs16.MarkScalarActual.source_global_bound
#print axioms Unified.LinearInputs16.MarkScalarActual.source_global_square
#print axioms Unified.LinearInputs16.MarkScalarActual.source_cut
#print axioms Unified.LinearInputs16.MarkScalarActual.scalar_bound
