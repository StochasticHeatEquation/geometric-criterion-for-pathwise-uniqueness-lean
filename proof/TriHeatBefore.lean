import TriHeatWeights
import TriHeatCond
import TriHeatPred

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem pre_tilt {s t : ℝ≥0} (ht : t < s) {C : Set Ω} (hc : MeasurableSet C)
    {Y : Twice P → ℝ} (my : Measurable[productF P F t] Y) (iy : Integrable Y (twice P)) :
    (∫ z in Triangle.first P ⁻¹' C, Y z ∂twice P) =
      ∫ z, weight P (F s) C (Triangle.first P z) * Y z ∂twice P := by
  have a : productF P F t ≤ completed (twice P) (base P F) s := by
    change (completed (twice P) (base P F)).rightCont t ≤ _
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le s (iInf_le _ ht)
  have h : ind (Triangle.first P ⁻¹' C) = ind C ∘ Triangle.first P := by
    funext z
    by_cases hz : Triangle.first P z ∈ C <;> simp [ind,hz]
  have eq := weight_eq (P:=P) (F.le s) hc
  refine tilt_eq ((completed (twice P) (base P F)).le s)
    ((first_law P).measurable hc) (w:=weight P (F s) C ∘ Triangle.first P) ?_
    (my.mono a le_rfl) iy
  rw [h]
  exact base_predict (measurable_const.indicator hc) ((integrable_const (1:ℝ)).indicator hc)
    (weight_meas _ _ _) (integrable_condExp.congr eq.symm) eq

def unfst (P : Measure Ω) := Triangle.first P ∘ (Prod.fst : Twice P × Space → Twice P)

theorem marginal (j : Joint (twice P) f₀ V₀ A B Q₀ φ) :
    MeasurePreserving (unfst P) Q₀ P :=
  (first_law P).comp ⟨measurable_fst,j.old_law⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem past_tilt (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t)
    (hm : ∀ i, Measurable (path (V₀ (φ i))))
    {s t : ℝ≥0} (ht : t < s) {C : Set Ω} (hc : MeasurableSet C)
    {D : Set Space} (hd : MeasurableSet[seen (id : Space → Space) t] D) :
    (∫ z in unfst P ⁻¹' C, ind D z.2 ∂Q₀) =
      ∫ z, weight P (F s) C (unfst P z) * ind D z.2 ∂Q₀ := by
  obtain ⟨U,hu,rfl⟩ := seen_le (Y:=id) t D hd
  have e := transfer_weight j.relative hm (pastField_cont t) ((first_law P).measurable hc)
    (((weight_meas P (F s) C).mono (F.le s) le_rfl).comp (first_law P).measurable)
    (fun z => weight_mem _ _ _ _) (fun i b =>
      pre_tilt ht hc (b.continuous.measurable.comp (visible (hx i) t))
        (Integrable.of_bound (b.continuous.measurable.comp
          ((pastField_cont t).measurable.comp (hm i))).aestronglyMeasurable ‖b‖
          (ae_of_all _ fun z => b.norm_coe_le_norm _))) hu
  exact e

end SHEUnified.TriHeat
end
