import FinitePassage.Projection

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08
open SHEUnified.G20Desc Unified.Theory14.Source
open SHEG14.Selected (origin origin_meas selected_eval origin_disjoint)
open SHEG14.V8 (Observed countOn)
open ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {δ : Index} {k : ℕ} {a γ : ℝ} {N : Ω → Measure Point}
    {t : ℝ≥0}

abbrev Cell (L : Layer δ k) := SHEG14.Marking.W (select L (intensity δ))

def liftCell (L : Layer δ k) (B : Cell L) : Window δ where
  carrier := origin L B.val
  measurable := origin_meas L B.property.1
  finite := by
    rw [← selected_eval L _ B.property.1]
    exact B.property.2

theorem layer_sigma (L : Layer δ k) : SigmaFinite (select L (intensity δ)) := by
  rw [projected]
  letI : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  letI : IsFiniteMeasure (((Stable.marks δ).restrict L.S).map L.tag) := marks_finite L
  infer_instance

def Lift (P : Measure Ω) (F : Filtration ℝ≥0 m) (N : Ω → Measure Point)
    (L : Layer δ k) : Prop :=
  ∃ (R : Measure (Ω × Cloud)) (_hR : IsProbabilityMeasure R)
    (D : MarkedPRM δ R (together F rainHistory)),
      (∀ E : Set Ω, R (Prod.fst ⁻¹' E) = P E) ∧
      (∀ᵐ z ∂R, N z.1 = select L (D.N z))

/-- Every retained PRM can be lifted. There is no chosen family of counts
in the input and no requirement of an ambient full stable driver. -/
theorem lift_observed (L : Layer δ k)
    (h : Observed (select L (intensity δ)) P F N) : Lift P F N L := by
  have : StandardBorelSpace Cloud := cloud_standard
  letI : SigmaFinite (select L (intensity δ)) := layer_sigma L
  let B := rainPRM δ
  let c := fun A : Cell L => countOn N A.val
  let d := fun A : Cell L => B.count (liftCell L A)
  obtain ⟨R,hR,D,he,ho,hc⟩ := SHEG14.Marking.couple
    (μ:=select L (intensity δ)) (N:=N) (M:=Driven.observed B L)
    (F:=F) (c:=c) (d:=d) B
    (fun A => h.measurable A.property.1) (fun A => B.measurable (liftCell L A))
    (fun A => h.version A.property.1 A.property.2)
    (fun A => by
      simp only [Driven.observed,selected_eval _ _ A.property.1]
      exact B.version (liftCell L A))
    (fun A => by
      unfold c d
      rw [h.count_law A.property.1 A.property.2,B.law,selected_eval L _ A.property.1] <;> rfl)
    (fun n A hA => h.count_disjoint n (fun i => (A i).val)
      (fun i => (A i).property.1) (fun i => (A i).property.2) hA)
    (fun n A hA => B.disjoint n (fun i => liftCell L (A i))
      (fun i j hij => origin_disjoint L (hA hij)))
    (fun t A ht => h.count_past t A.property.1 A.property.2 ht)
    (fun t A ht => B.past t (liftCell L A) (fun q hq => ht (relabel L q) hq.1))
    (fun t => indep_of_indep_of_le_right (h.future t)
      (iSup_le fun A => (Observed.count_future N t A.val.property.1
        A.val.property.2 A.property).comap_le))
  refine ⟨R,hR,D,ho,?_⟩
  filter_upwards [hc] with z hz
  rw [he]
  exact hz

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.Cell
#print axioms SHEClosed.Actual.Passage.Cell
#check @SHEClosed.Actual.Passage.liftCell
#print axioms SHEClosed.Actual.Passage.liftCell
#check @SHEClosed.Actual.Passage.layer_sigma
#print axioms SHEClosed.Actual.Passage.layer_sigma
#check @SHEClosed.Actual.Passage.Lift
#print axioms SHEClosed.Actual.Passage.Lift
#check @SHEClosed.Actual.Passage.lift_observed
#print axioms SHEClosed.Actual.Passage.lift_observed
