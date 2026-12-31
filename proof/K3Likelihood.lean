import K3Cut
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory10 Unified.Shift
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)

def quiet : Set Ω := {ω | D.count B ω = 0}
def L := (quiet D B).indicator (fun _ => Real.exp ((intensity a).real B.carrier))

theorem adapted {t : ℝ≥0} (ht : ∀ p ∈ B.carrier, p.1 ≤ t) :
    Measurable[F t] (L D B) := by
  have hm : MeasurableSet[F t] (quiet D B) := (D.past t B ht) (measurableSet_singleton 0)
  let : MeasurableSpace Ω := F t
  exact measurable_const.indicator hm

theorem moments {b : ℝ≥0} (hb : ∀ p ∈ B.carrier, b < p.1)
    {E : Set Ω} (he : MeasurableSet[F b] E) :
    (∫ ω in E, L D B ω ∂P) = P.real E ∧
    (∫ ω in E, (L D B ω)^2 ∂P) = Real.exp ((intensity a).real B.carrier) * P.real E := by
  have mq : MeasurableSet (quiet D B) := D.measurable B (measurableSet_singleton 0)
  have mi : P (quiet D B ∩ E) = P E * P (quiet D B) := by
    rw [inter_comm]
    exact (Indep_iff _ _ _).mp (D.future b) _ _ he ((future_count D b B hb) (measurableSet_singleton 0))
  have v : P (quiet D B) = ENNReal.ofReal (Real.exp (-(intensity a).real B.carrier)) :=
    D.void_probability B
  have sq : (fun ω => (L D B ω)^2) = (quiet D B).indicator
      (fun _ => Real.exp ((intensity a).real B.carrier)^2) := by
    funext ω
    by_cases h : ω ∈ quiet D B <;> simp [L,h]
  rw [sq,L,integral_indicator mq,integral_indicator mq,Measure.restrict_restrict mq]
  simp only [setIntegral_const,measureReal_def,mi,v,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  rw [Real.exp_neg]
  constructor <;> field_simp

theorem change :
    P.withDensity (fun ω => ENNReal.ofReal (L D B ω)) = P[|absent D B] := by
  ext E he
  rw [withDensity_apply _ he,cond_apply (absent_meas D B)]
  let c := Real.exp ((intensity a).real B.carrier)
  have h : (fun ω => ENNReal.ofReal (L D B ω)) =ᵐ[P.restrict E]
      (absent D B).indicator (fun _ => ENNReal.ofReal c) := by
    filter_upwards [ae_restrict_of_ae (D.version B)] with ω hw
    have e : ω ∈ absent D B ↔ ω ∈ quiet D B := by
      change (D.N ω B.carrier = 0) ↔ (D.count B ω = 0)
      simp [hw]
    by_cases hq : ω ∈ quiet D B <;> simp [L,e,hq,c]
  rw [lintegral_congr_ae h,lintegral_indicator (absent_meas D B),
    Measure.restrict_restrict (absent_meas D B),lintegral_const,Measure.restrict_apply_univ,
    absent_prob,Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _),inv_inv]

#print axioms adapted
#print axioms moments
#print axioms change
end SHEUnified.K3.Cut