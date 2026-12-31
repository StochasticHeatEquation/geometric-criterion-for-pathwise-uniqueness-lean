import Unified.Theory15.WeakPastDetectionRead
import Unified.Theory15.WeakPastDetectionDyadic
import Unified.Local17.ManyBoundary
import SHEUnified.K4.BoundaryLocalTest

/-! Any supplied a.s. real-vague limit B is itself measurable in the
preterminal past. For each deterministic open set and deterministic
lag the conditional hit probability is the original transition applied
to the actual recovered-state event. No ball/lag restriction is imposed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open SHEClosed.Actual SHEClosed.Joint
open scoped NNReal ENNReal Topology ENat

noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

def openBoundaryTest (U : Set ℝ) : Set FM :=
  {ν | (frontier {y | (Shift.recoveredProfile ν y : ℝ) = 0} ∩ U).Nonempty}

theorem openBoundaryTest_meas {U : Set ℝ} (hu : IsOpen U) :
    MeasurableSet (openBoundaryTest U) := by
  have hm := Local17.Physical.many_boundary_borel 1 (W := U) hu
  simp only [Nat.cast_one,Set.one_le_encard_iff_nonempty] at hm
  have e : openBoundaryTest U =
      {ν : FM | (Local17.Physical.lateBoundary ν ∩ U).Nonempty} := by
    ext ν
    have h : {x | (Shift.recoveredProfile ν x : ℝ) = 0} =
        {x | 0 < Resolve.value ν x}ᶜ := by
      ext x
      change (Shift.recoveredProfile ν x : ℝ) = 0 ↔ ¬ 0 < (Shift.recoveredProfile ν x : ℝ)
      rw [not_lt]
      exact ⟨fun t => t.le,fun t => le_antisymm t (NNReal.coe_nonneg _)⟩
    unfold openBoundaryTest Local17.Physical.lateBoundary
    simp only [Set.mem_setOf_eq,h,frontier_compl]
  rw [e]
  exact hm

theorem open_mass_test {ν : Measure ℝ} {Γ : Set ℝ} (h : ν.support = Γ)
    {U : Set ℝ} (hu : IsOpen U) : 0 < ν U ↔ (Γ ∩ U).Nonempty := by
  rw [← h]
  constructor
  · intro pos
    obtain ⟨x,hU,hx⟩ := Measure.nonempty_inter_support_of_pos pos
    exact ⟨x,hx,hU⟩
  · rintro ⟨x,hx,hU⟩
    exact (Measure.mem_support_iff_forall (μ := ν) x).mp hx U (hu.mem_nhds hU)

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T k ρ : ℝ} {Φ : FM → ℝ} {B : Ω → Measure ℝ}

/-- B need not be provided as a measurable function. Also compare with
every arbitrary alternative limit of the same unshifted sequence. -/
theorem given_dyadic_limit_past (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    Measurable[beforeTerminal F T] B ∧ Measurable B ∧ IsProbabilityMeasure (P.map B) ∧
    ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
      B =ᵐ[P] B' ∧ P.map B = P.map B' := by
  have path := (weak_dyadic_data sol ht).2.1
  obtain ⟨V,hV,same⟩ := SHEUnified.K4.dyadic_boundary_version path ht mf dom lim
  have mv := hV.1
  rw [dyadicInfo_sup_eq F ht] at mv
  have pre : Measurable[beforeTerminal F T] B := by
    intro E hE
    have eq : (V ⁻¹' E) =ᵐ[P] (B ⁻¹' E) := by
      filter_upwards [same] with w hw
      change V w ∈ E ↔ B w ∈ E
      rw [hw]
    have inc : F 0 ≤ beforeTerminal F T :=
      le_iSup_of_le 0 (le_iSup_of_le (Real.toNNReal_pos.mpr ht) le_rfl)
    rw [← symmDiff_symmDiff_cancel_left (V ⁻¹' E) (B ⁻¹' E)]
    exact (mv hE).symmDiff (inc _ (Filtration.IsComplete.measurableSet_of_null
      (measure_symmDiff_eq_zero_iff.mpr eq) 0))
  have mb : Measurable B := pre.mono (beforeTerminal_le F T) le_rfl
  refine ⟨pre,mb,(Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance,?_⟩
  intro B' lim'
  suffices h : B =ᵐ[P] B' from ⟨h,Measure.map_congr h⟩
  filter_upwards [lim,lim'] with w h h'
  let := h.1
  let := h'.1
  exact Measure.ext_of_integral_eq_on_compactlySupported
    (fun g => tendsto_nhds_unique (h.2 g) (h'.2 g))

/-- This statement uses only the support equality and the actual weak
solution. It does not ask for a separate conditional restart on B. -/
theorem given_open_conditional (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (U : Set ℝ) (hu : IsOpen U) (s : ℝ) (hs : 0 ≤ s) (le : s ≤ T) :
    P[({w | 0 < B w U} : Set Ω).indicator (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
      fun w => (K s.toNNReal (X (T-s).toNNReal w)).real (openBoundaryTest U) := by
  obtain ⟨_,path,_,_,tr,_⟩ := weak_dyadic_data sol ht
  let A := openBoundaryTest U
  let f : FM → ℝ := A.indicator (fun _ => 1)
  have ma : MeasurableSet A := openBoundaryTest_meas hu
  have mf : Measurable f := measurable_const.indicator ma
  have mx : Measurable (X T.toNNReal) := path.adapted.measurable
  have i : Integrable (fun w => f (X T.toNNReal w)) P :=
    (integrable_const (1:ℝ)).indicator (mx ma)
  have e : (T-s).toNNReal + s.toNNReal = T.toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr le) hs,sub_add_cancel]
  have cp := kernelProjection (s := (T-s).toNNReal) path.adapted (tr s.toNNReal) mf
    (by rw [e]; exact i)
  rw [e] at cp
  have eq : ({w | 0 < B w U} : Set Ω).indicator (fun _ => (1:ℝ)) =ᵐ[P]
      fun w => f (X T.toNNReal w) := by
    filter_upwards [supp] with w hw
    have test : 0 < B w U ↔ X T.toNNReal w ∈ A := open_mass_test hw hu
    by_cases h : 0 < B w U
    · rw [indicator_of_mem (show w ∈ {z | 0 < B z U} from h)]
      exact (indicator_of_mem (test.mp h) (fun _ => (1:ℝ))).symm
    · rw [indicator_of_notMem (show w ∉ {z | 0 < B z U} from h)]
      exact (indicator_of_notMem (mt test.mpr h) (fun _ => (1:ℝ))).symm
  refine (condExp_congr_ae eq).trans (cp.trans ?_)
  exact ae_of_all _ fun _ => integral_indicator_one ma

theorem given_open_probability (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mb : Measurable B)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (U : Set ℝ) (hu : IsOpen U) :
    (P.map B) {ν | 0 < ν U} = K T.toNNReal μ (openBoundaryTest U) := by
  have laws : ∀ t, P.map (X t) = K t μ := by
    rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
    · exact Shift.white_from_state (Local17.Zoom.start_of_weak h)
    · exact Shift.jump_from_state (Local17.Zoom.Jump.start_of_local h)
  have mx : Measurable (X T.toNNReal) := (weak_dyadic_data sol ht).2.1.adapted.measurable
  have test : MeasurableSet {ν : Measure ℝ | 0 < ν U} :=
    measurableSet_lt measurable_const (Measure.measurable_coe hu.measurableSet)
  rw [Measure.map_apply mb test,← laws T.toNNReal,Measure.map_apply mx (openBoundaryTest_meas hu)]
  apply measure_congr
  filter_upwards [supp] with w hw
  change 0 < B w U ↔ (recoveredBoundary X T w ∩ U).Nonempty
  exact open_mass_test hw hu

end Unified.Theory15
end

#check @Unified.Theory15.openBoundaryTest_meas
#print axioms Unified.Theory15.openBoundaryTest_meas
#check @Unified.Theory15.open_mass_test
#print axioms Unified.Theory15.open_mass_test
#check @Unified.Theory15.given_dyadic_limit_past
#print axioms Unified.Theory15.given_dyadic_limit_past
#check @Unified.Theory15.given_open_conditional
#print axioms Unified.Theory15.given_open_conditional
#check @Unified.Theory15.given_open_probability
#print axioms Unified.Theory15.given_open_probability
