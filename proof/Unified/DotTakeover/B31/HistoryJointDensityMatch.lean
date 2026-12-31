import Unified.DotTakeover.B31.HistoryJointDensityEquiv
import Unified.DotTakeover.B31.HistoryEvents
import Unified.DotTakeover.B31.HistoryJointTransfer

/-! Exact correspondence between the countable measurable event and the
original left-density equality, followed by transfer to the given joint
conditional law. No stochastic integral or solution property is assumed
under the conditional law. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.Decode
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

variable {U : Type*} [MeasurableSpace U]

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] {a : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {v : Paths.Field Ω} {N : Ω → U} {L : Ω → B}

private theorem jointLeftDensityEvent_original
    (h : Shift.RandomPaths P F a ξ X v) (hl : LocalField P v) :
    ∀ᵐ ω ∂P, full X v N ω ∈ jointLeftDensityEvent U := by
  filter_upwards [h.cadlag,Measure.ae_ae_of_ae_prod h.leftDensity,
    limit_rep h.predictable hl] with ω hcad hleft hv
  apply (jointLeftDensityEvent_iff hcad).mpr
  have he : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) (n:ℝ) := by
    ext s
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    exact ⟨fun hs => ⟨(exists_nat_ge s).choose,hs,(exists_nat_ge s).choose_spec⟩,
      fun ⟨_,hs,_⟩ => hs⟩
  rw [he,ae_restrict_iUnion_iff]
  intro n
  have hd := Measure.ae_ae_of_ae_prod (display_eq (path v) ω n)
  have hs : Ioc (0:ℝ) (n:ℝ) ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have hv' := ae_restrict_of_ae_restrict_of_subset hs hv
  have hl' := ae_restrict_of_ae_restrict_of_subset hs hleft
  filter_upwards [hd,hv',hl'] with s hd' hv'' hl''
  change ((Function.leftLim (fun t => X t ω) s.toNNReal : FiniteMeasure ℝ) : Measure ℝ) =
    Paths.densityMeasure (densityRead (path v ω) s)
  rw [hl'']
  apply withDensity_congr_ae
  filter_upwards [hd',hv''] with y hy hz
  change ((v s.toNNReal ω y : ℝ≥0) : ℝ≥0∞) =
    ((display (path v) s.toNNReal ω y : ℝ≥0) : ℝ≥0∞)
  exact congrArg (fun q : ℝ≥0 => (q:ℝ≥0∞))
    (hz.symm.trans (NNReal.coe_injective hy.symm))

theorem joint_left_density_event (h : Shift.RandomPaths P F a ξ X v)
    (hl : LocalField P v) (hN : Measurable N) (hL : Measurable L)
    (K : Kernel B (JointTape U)) [IsMarkovKernel K]
    (hK : HasCondDistrib (full X v N) L K P) :
    MeasurableSet (jointLeftDensityEvent U) ∧
    (∀ᵐ ω ∂P, full X v N ω ∈ jointLeftDensityEvent U) ∧
    ∀ᵐ b ∂P.map L, ∀ᵐ z ∂K b, z ∈ jointLeftDensityEvent U := by
  let E := jointLeftDensityEvent U
  have hE : MeasurableSet E := jointLeftDensityEvent_meas
  have horig : ∀ᵐ ω ∂P, full X v N ω ∈ E := jointLeftDensityEvent_original h hl
  refine ⟨hE,horig,?_⟩
  have hm : Measurable (full X v N) := meas_full h hl hN
  exact joint_event_transfer hm hL K hK hE horig

end SHEUnified.Group11.Fibre.Decode
#check @SHEUnified.Group11.Fibre.Decode.joint_left_density_event
#print axioms SHEUnified.Group11.Fibre.Decode.joint_left_density_event

#print axioms SHEUnified.Group11.Fibre.Decode.jointLeftDensityEvent_iff
