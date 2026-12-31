import Unified.ConvStable
import Unified.ConvIntegrand
import Unified.ConvPair

/-! Pairing the stable space-time stochastic convolution with a source. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Conv
open Unified.Stable
variable {Ω : Type*} {u : Paths.Field Ω} {γ : ℝ} {T : ℝ≥0}

theorem jump_field (G : Mild.Source) :
    markedSlice (fun ω s y ↦ ⟪test G,integrand T γ u s ω y⟫_ℝ) 0 T univ =
      timeMarkField γ u (G.potential T) := by
  funext z
  rcases z with ⟨ω,v,y,q⟩
  by_cases hv : 0 < v
  · by_cases ht : v ≤ T
    · simp only [markedSlice,indicator_of_mem
        (show (v,y,q) ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 T from ⟨trivial,hv,ht⟩),
        integrand,inner_smul_right,atom_pair G T v y hv,timeMarkField]
      ring
    · have htv : (T:ℝ) ≤ v := NNReal.coe_le_coe.mpr (le_of_not_ge ht)
      simp [markedSlice,timeMarkField,ht,G.potential_eq T v hv,Ioc_eq_empty_of_le htv]
  · simp [markedSlice,timeMarkField,Mild.Source.potential,Mild.Source.kernel,Mild.backward,
      Mild.onTime,hv]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Index} {D : MarkedPRM α P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {ι : Type*} {b : HilbertBasis ι ℝ Space} {M : ℝ≥0 → Ω → Space}

theorem jump_pair (h : LocalSolution D γ μ X u)
    (j : Tail.Jump b D (integrand T γ u) 0 T univ M) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      ⟪test G,init T μ + M T ω⟫_ℝ := by
  obtain ⟨I,hi,he⟩ := h.duality T G
  have hj := j.scalarize (integrand_pred h.paths.predictable T γ) MeasurableSet.univ
    (stable_clock h T) (test G)
  rw [jump_field] at hj
  filter_upwards [he,hi.unique hj] with ω hw hω
  rw [hw.2,hω T,inner_add_right,init_pair]
  rfl

end Unified.Conv
#print axioms Unified.Conv.jump_pair
