import Unified.Local18.WeakHeightLowRandomRead
import Unified.Local18.WeakHeightLowRandomReg
import Unified.Local18.WeakHeightLowRandomProjection
import Unified.Local18.WeakHeightLowScaled
import Unified.Local18.ActualPositiveBands
import ScaledProbe

/-! Conditional low height at times 400+r on arbitrary random initial
measures. The initial subfield may be strictly smaller than F_0.
The scalar cap threshold is arbitrary and the constant is chosen before
any sample space, law, initial measure, or residual. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v

def initialHeight {Ω : Type*} (u : Paths.Field Ω) (w : Ω) (z : ℝ × ℝ) : ℝ :=
  u (400+z.1).toNNReal w z.2

theorem initialHeight_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) :
    Measurable (Function.uncurry (initialHeight u)) := by
  have h := zoomHeightMeasurable hu 1 0 400 0
  have e : initialHeight u = zoomHeight u 1 0 400 0 := by
    funext w z
    simp [initialHeight,zoomHeight,CriticalGeometry.height]
  rw [e]
  exact h

theorem initial_low_height {K : Law} {α γ H : ℝ}
    (actual : actualLaw.{0} K α γ) (ha : 1 < α) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
      {ξ : Ω → FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      A ≤ F 0 → Shift.RandomPaths P F α ξ X u → InitialStateProjection (A := A) P X ξ K →
      ∀ᵐ z ∂slab, ∀ᵐ w ∂P,
        P[{w | initialHeight u w z ≤ H}.indicator (fun _ => (1:ℝ)) | A] w ≤
          C*(1+∫ y, heatKernel (400+z.1) (z.2-y) ∂(ξ w : Measure ℝ))^(-10*α) := by
  obtain ⟨B,hB,bands⟩ := actual_pointwise_bands actual
  obtain ⟨hg,hg'⟩ := actual_band_exponents actual
  obtain ⟨C,pC,bd⟩ := actual_window_cap actual ha hg hg' hB hH
    (fun ν hn => (bands ν hn 0).2)
  let k := powerIndex α γ
  refine ⟨C,pC,?_⟩
  intro Ω A m P prob F ξ X u hA path proj
  have reg := random_state_regular actual hA path.adapted proj
  have read := random_height_read_on_slab_prod path reg (by norm_num : (0:ℝ) < 400)
    zero_lt_one k 0
  have read' : ∀ᵐ z ∂slab, ∀ᵐ w ∂P,
      initialHeight u w z = (readProfile (X (400+z.1).toNNReal w) z.2 : ℝ) := by
    simpa only [initialHeight,zoomHeight,CriticalGeometry.height,Real.one_rpow,one_mul,Real.sqrt_one,zero_add] using read
  filter_upwards [read',(Measure.quasiMeasurePreserving_fst
    (ν := (volume : Measure ℝ))).ae (show ∀ᵐ r ∂slabTime, r ∈ Icc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Icc)] with z rz ht
  let D := 400+z.1
  have hD : D ∈ Icc (400:ℝ) 401 := by unfold D; constructor <;> linarith [ht.1,ht.2]
  have pD : 0 < D := by linarith [hD.1]
  let T := D.toNNReal
  let J (ν : FM) := capRead k D H (Local17.Physical.focus D k z.2 ν)
  have mj : Measurable J := (capRead_meas k D H).comp (focus_meas D k z.2)
  have ij : Integrable (fun w => J (X T w)) P :=
    (integrable_const (1:ℝ)).mono' (mj.comp path.adapted.measurable).aestronglyMeasurable
      (ae_of_all _ fun w => (Real.norm_of_nonneg (capRead_range k D H _).1).trans_le (capRead_range k D H _).2)
  have eq : {w | initialHeight u w z ≤ H}.indicator (fun _ => (1:ℝ)) =ᵐ[P] fun w => J (X T w) := by
    filter_upwards [rz,reg T (Real.toNNReal_pos.mpr pD)] with w hw rw
    have e := CriticalGeometry.zoomValue pD k z.2 rw 0
    change (readProfile (Local17.Physical.focus D k z.2 (X T w)) 0 : ℝ) =
      D^(-k)*(readProfile (X T w) (0*Real.sqrt D+z.2) : ℝ) at e
    rw [zero_mul,zero_add] at e
    have e' : (readProfile (Local17.Physical.focus D k z.2 (X T w)) 0 : ℝ) =
        D^(-k)*initialHeight u w z := e.trans (congrArg _ hw.symm)
    have iff : (readProfile (Local17.Physical.focus D k z.2 (X T w)) 0 : ℝ) ≤ D^(-k)*H ↔
        initialHeight u w z ≤ H := by
      rw [e',mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos pD _)]
    change _ = capRead k D H (Local17.Physical.focus D k z.2 (X T w))
    by_cases hcap : initialHeight u w z ≤ H
    · rw [indicator_of_mem hcap]
      simp [capRead,iff.mpr hcap]
    · rw [indicator_of_notMem hcap]
      have hn : ¬ (readProfile (Local17.Physical.focus D k z.2 (X T w)) 0 : ℝ) ≤ D^(-k)*H :=
        fun hp => hcap (iff.mp hp)
      simp [capRead,hn]
  have ep := proj T J mj ij
  filter_upwards [condExp_congr_ae (m := A) eq,ep] with w ew hw
  rw [ew,hw]
  have le := bd (ξ w) 1 D 0 z.2 zero_lt_one hD
  have eh := heatZoom (ξ w) zero_lt_one pD k 0 z.2
  have eH : (∫ y, heatKernel D (z.2-y) ∂(zoomState (ξ w) 1 k 0 : Measure ℝ)) =
      ∫ y, heatKernel D (z.2-y) ∂(ξ w : Measure ℝ) := by
    change (∫ y, heatKernel D (z.2-y) ∂(zoomState (ξ w) 1 k 0 : Measure ℝ)) =
      (1:ℝ)^(-k)*HeatStart.evolve (ξ w) (1*D) (0+Real.sqrt 1*z.2) at eh
    simpa only [Real.one_rpow,one_mul,Real.sqrt_one,zero_add,HeatStart.evolve] using eh
  change _ ≤ C*(1+(∫ y, heatKernel D (z.2-y) ∂(zoomState (ξ w) 1 k 0 : Measure ℝ)))^(-10*α) at le
  rw [eH] at le
  simpa only [J,T,one_mul,Real.sqrt_one,zero_add] using le

end Unified.Local18
#print axioms Unified.Local18.initial_low_height
#check @Unified.Local18.initial_low_height
