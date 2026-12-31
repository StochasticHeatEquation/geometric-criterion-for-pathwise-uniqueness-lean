import R9CanonicalWeight
import CMHeatEvent
import Unified.Local17.PhysicalMoment
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)


open G23.JointLaw (WhiteData whiteRecord)

def Screen (h k x b C L : ℝ) (n : ℕ) (V : FiniteMeasure ℝ) : Prop :=
  let Z := ENNReal.ofReal (h^(-k-1/2)) • (V : Measure ℝ).map (fun y => (y-x)/Real.sqrt h)
  (L⁻¹ ≤ (∫ y, heatKernel 1 (0-y) ∂Z) ∧ (∫ y, heatKernel 128 (0-y) ∂Z) ≤ L) ∧
  ∀ i ≤ n, (b^i)^(-k) * (∫ y, heatKernel (127*b^i+h) (x-y) ∂V.toMeasure) ≤ C

theorem screen_iff {b k C L : ℝ} {n : ℕ} (eh : (h:ℝ) = b^n) (V : FiniteMeasure ℝ) :
    Screen h k x b C L n V ↔
      Physical.focus h k x V ∈ Local18.box L ∧ gridEvent x k b C n V := by
  change ((L⁻¹ ≤ HeatStart.evolve (Physical.focus h k x V) 1 0 ∧
    HeatStart.evolve (Physical.focus h k x V) 128 0 ≤ L) ∧ _) ↔ _
  rw [Physical.centered, Physical.centered,eh]
  rfl

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem integrable_weight {V : Ω → ℝ} {C : ℝ} (mv : Measurable[F s] V)
    (bound : ∀ z, 0 ≤ V z ∧ V z ≤ C) : Integrable V P := by
  apply (integrable_const C).mono' (mv.mono (F.le s) le_rfl).aestronglyMeasurable
  exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg (bound z).1]; exact (bound z).2

theorem marked_rectangle (α : Stable.Index) (s : ℝ≥0) {b k C L : ℝ} {n : ℕ}
    (eh : (h:ℝ) = b^n) {V : Sample α → ℝ} {U : Sample α → Strong.State}
    (mv : Measurable[DS5.Config.F α s] V) (bound : ∀ z, 0 ≤ V z ∧ V z ≤ (h:ℝ)^(k+1/2))
    (support : ∀ z, 0 < V z → Screen h k x b C L n (U z)) :
    ∃ w : MarkedData → ℝ, Measurable[Gate.markPast (driver α) s] w ∧
      V =ᵐ[probLaw α] w ∘ fullArray (driver α) .all ∧
      (∀ᵐ z ∂probLaw α, 0 < w (fullArray (driver α) .all z) →
        Physical.focus h k x (U z) ∈ Local18.box L) ∧
      (∀ᵐ z ∂probLaw α, 0 < w (fullArray (driver α) .all z) →
        gridEvent x k b C n (U z)) := by
  obtain ⟨w,mw,e⟩ := marked_array_weight α s (integrable_weight mv bound) mv
  refine ⟨w,mw,e,?_,?_⟩
  · filter_upwards [e] with z ez hz
    exact ((screen_iff eh _).mp (support z (by rw [ez]; exact hz))).1
  filter_upwards [e] with z ez hz
  exact ((screen_iff eh _).mp (support z (by rw [ez]; exact hz))).2

theorem white_rectangle (W : WhiteNoise P F) (ν : Measure Unit) [IsProbabilityMeasure ν]
    (s : ℝ≥0) {b k C L : ℝ} {n : ℕ}
    (eh : (h:ℝ) = b^n) {V : Canon.Sample W ν → ℝ} {U : Canon.Sample W ν → Strong.State}
    (mv : Measurable[Canon.history W ν s] V) (bound : ∀ z, 0 ≤ V z ∧ V z ≤ (h:ℝ)^(k+1/2))
    (support : ∀ z, 0 < V z → Screen h k x b C L n (U z)) :
    ∃ w : WhiteData → ℝ, Measurable[arrayPast (Canon.driver W ν) s] w ∧
      V =ᵐ[Canon.law W ν] w ∘ whiteRecord (Canon.driver W ν) ∧
      (∀ᵐ z ∂Canon.law W ν, 0 < w (whiteRecord (Canon.driver W ν) z) →
        Physical.focus h k x (U z) ∈ Local18.box L) ∧
      (∀ᵐ z ∂Canon.law W ν, 0 < w (whiteRecord (Canon.driver W ν) z) →
        gridEvent x k b C n (U z)) := by
  obtain ⟨w,mw,e⟩ := white_array_weight W ν s (integrable_weight mv bound) mv
  refine ⟨w,mw,e,?_,?_⟩
  · filter_upwards [e] with z ez hz
    exact ((screen_iff eh _).mp (support z (by rw [ez]; exact hz))).1
  filter_upwards [e] with z ez hz
  exact ((screen_iff eh _).mp (support z (by rw [ez]; exact hz))).2

end DotCM.Fields
#check @DotCM.Fields.screen_iff
#print axioms DotCM.Fields.screen_iff
#check @DotCM.Fields.integrable_weight
#print axioms DotCM.Fields.integrable_weight
#check @DotCM.Fields.marked_rectangle
#print axioms DotCM.Fields.marked_rectangle
#check @DotCM.Fields.white_rectangle
#print axioms DotCM.Fields.white_rectangle
