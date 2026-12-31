import K3Elapsed
import Unified.ResolveCondition
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Unified.Stable
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}
    {X : Paths.Process Ω} {u : Paths.Field Ω}


open Unified.Gaussian Unified.Theory10 Group13.Band
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}


open Unified.Shift
variable {E : Set Ω}

theorem event_law (D : MarkedPRM a P F) (B : Window a)
    (hm : MeasurableSet[F 0] E) (hp : P E ≠ 0) :
    (P[|absent D B]) E = P E ∧
    MeasurePreserving (Subtype.val : E → Ω)
      ((conditioned hm hp)[|absent (conditionPRM D hm hp) B])
      ((P[|absent D B])[|E]) := by
  let D' := conditionPRM D hm hp
  have h := conditioned_preserving hm hp
  have mE := F.le 0 _ hm
  have mA := absent_meas D B
  have eq (S : Set Ω) (mS : MeasurableSet S) :
      (conditioned hm hp) (Subtype.val ⁻¹' S) = (P E)⁻¹ * P (E ∩ S) := by
    rw [← Measure.map_apply h.measurable mS,h.map_eq,cond_apply mE]
  have prob : (conditioned hm hp) (absent D' B) = P (absent D B) := by
    rw [absent_prob D' B,absent_prob D B]
  have e := eq (absent D B) mA
  change (conditioned hm hp) (absent D' B) = _ at e
  rw [prob] at e
  have pe : (P[|absent D B]) E = P E := by
    have hh := congrArg (fun x => P E * x) e
    simp only [← mul_assoc,ENNReal.mul_inv_cancel hp (measure_ne_top P E),one_mul] at hh
    rw [cond_apply mA,inter_comm,← hh,mul_left_comm,ENNReal.inv_mul_cancel
      (absent_pos D B).ne' (measure_ne_top P _),mul_one]
  refine ⟨pe,measurable_subtypeVal,?_⟩
  ext S hs
  rw [Measure.map_apply measurable_subtypeVal hs,cond_apply (absent_meas D' B),
    cond_apply mE,pe,prob,cond_apply mA]
  change (P (absent D B))⁻¹ * (conditioned hm hp) (Subtype.val ⁻¹' (absent D B ∩ S)) = _
  rw [eq _ (mA.inter hs),mul_left_comm,inter_left_comm]

theorem event_evolution {ξ : Ω → FiniteMeasure ℝ} (h : JumpEvolution D γ ξ X u)
    (hm : MeasurableSet[F 0] E) (hp : P E ≠ 0) :
    JumpEvolution (conditionPRM D hm hp) γ (fun w => ξ w.val)
      (fun t w => X t w.val) (fun t w => u t w.val) := by
  refine ⟨h.admissible,h.paths.condition hm hp,?_⟩
  intro φ hφ
  obtain ⟨I,hi,he⟩ := h.equation φ hφ
  exact ⟨_,condition_compensated hi hm hp,he.condition hm hp (.of_forall fun _ _ => rfl)⟩

#print axioms event_law
#print axioms event_evolution
end SHEUnified.K3.Cut