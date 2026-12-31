import Unified.Theory09.LeftPredictable
import Unified.Theory09.Expect

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {v : Ω × Point → ℝ} {A : Ω → Point → ℝ}


def markBill (M : Ω → Measure Point) (θ : Ω → ℝ≥0) (A : Ω → Point → ℝ) (ω : Ω) :=
  ∫ p in before (θ ω), A ω p ∂M ω

def compensatedBill (D : MarkedPRM a P F) (θ : Ω → ℝ≥0) (A : Ω → Point → ℝ) : Prop :=
  Integrable (markBill D.N θ A) P ∧ Integrable (markBill (fun _ => intensity a) θ A) P ∧
    (∫ ω, markBill D.N θ A ω ∂P) = ∫ ω, markBill (fun _ => intensity a) θ A ω ∂P

theorem bill_compensation (D : MarkedPRM a P F) (hv : MarkedPredictable F v)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (he : ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → A ω p = v (ω,p))
    (hi : (∫⁻ ω, ∫⁻ p in before (θ ω), ‖v (ω,p)‖ₑ ∂intensity a ∂P) < ∞) :
    compensatedBill D θ A := by
  let U := v - (later θ).indicator v
  have hu : MarkedPredictable F U := Measurable.sub hv (hv.later_part hθ)
  have eq (ω : Ω) (p : Point) : U (ω,p) = (before (θ ω)).indicator (fun q => v (ω,q)) p := by
    by_cases h : θ ω < p.1
    · simp [U,later,before,h,h.not_ge]
    · simp [U,later,before,h,le_of_not_gt h]
  have hU : cutOffAt T U := by
    intro ω p hp
    simp [U,later,(ht ω).trans_lt hp]
  have hInt : Integrable U (P.prod (intensity a)) := by
    refine ⟨hu.measurable.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_prod _ hu.measurable.eNorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hi
    rw [← lintegral_indicator (before_meas _)]
    apply lintegral_congr
    intro p
    rw [eq]
    by_cases hp : p ∈ before (θ ω) <;> simp [hp]
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have hbill (M : Ω → Measure Point) (hz : ∀ᵐ ω ∂P, M ω {p : Point | p.1 = 0} = 0) :
      markBill M θ A =ᵐ[P] (fun ω => ∫ p, U (ω,p) ∂M ω) := by
    filter_upwards [he,hz] with ω hw hz'
    simp_rw [eq]
    rw [integral_indicator (before_meas _),markBill]
    apply setIntegral_congr_ae (before_meas _)
    have ht' : ∀ᵐ p ∂M ω, p.1 ≠ 0 := by simpa [ae_iff] using hz'
    filter_upwards [ht'] with p hp _
    exact hw p (lt_of_le_of_ne bot_le hp.symm)
  have hN := hbill D.N hzero
  have hν := hbill (fun _ => intensity a) (ae_of_all _ fun _ => time_fibre_null a 0)
  obtain ⟨hV,hm⟩ := value_centered D hu hInt T
  have hν' := hInt.integral_prod_left.congr hν.symm
  have hsum : markBill D.N θ A =ᵐ[P] D.value U T + markBill (fun _ => intensity a) θ A := by
    filter_upwards [hN,hν] with ω hn hi'
    rw [hn,Pi.add_apply,hi',MarkedPRM.value,← total_eq_value_aux a _ hU ω,compensatedTotal,
      sub_add_cancel]
  refine ⟨(hV.add hν').congr hsum.symm,hν',?_⟩
  rw [integral_congr_ae hsum,integral_add' hV hν',hm,zero_add]

end Unified.Theory09
