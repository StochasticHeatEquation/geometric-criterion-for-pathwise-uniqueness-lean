import FinitePassage.Observed
import NativeRecord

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

variable {L : Layer δ k}

theorem lift_atomic (hk : 0 < k) (prm : Observed (SHEG14.Selected.rate k) P F N) :
    Lift P F N (atomic planeIndex hk) := by
  obtain ⟨R,hR,D,d,e,_⟩ := physical_coupling hk prm.atom_law
  exact ⟨R,hR,D,d,e⟩

theorem lift_plane (hk : 0 < k) (A : SHEUnified.K2.FilteredPlane.Raw P F k) :
    Lift P F A.points (atomic planeIndex hk) := by
  obtain ⟨R,hR,D,d,e,_⟩ := physical_coupling hk (nativeLaw A hk)
  exact ⟨R,hR,D,d,e⟩

theorem lift_truncated (δ : Index) (hk : 0 < k)
    (prm : Observed ((intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(k:ℝ)) (k:ℝ))) P F N) :
    Lift P F N (truncated δ hk) := by
  apply lift_observed
  rw [truncated_intensity]
  exact prm

theorem Lift.carries (l : Lift P F N L) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) :
    Carries P (physicalPath N L μ b hk r) (physicalField N L μ b hk r) := by
  obtain ⟨R,hR,D,d,e⟩ := l
  have hc := usual_complete (together F rainHistory) R
  exact carries_on_extension (l:=ambient R) (π:=Prod.fst) (Q:=completedLaw R)
    (G:=SHEUnified.G20Desc.usual (together F rainHistory) R) (usualPRM D) L μ b hk r d e

theorem Lift.marginal (l : Lift P F N L) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (h : Admissible a γ) (ht : 0 < t) :
    AEMeasurable (physicalPath N L μ b hk h.range t) P ∧
    P.map (physicalPath N L μ b hk h.range t) =
      (Tight.sourceLaw δ).map (observation (Tight.madeDriver δ) L μ b hk h.range t) := by
  obtain ⟨R,hR,D,d,e⟩ := l
  have hc := usual_complete (together F rainHistory) R
  exact physical_marginal (l:=ambient R) (π:=Prod.fst) (Q:=completedLaw R)
    (G:=SHEUnified.G20Desc.usual (together F rainHistory) R) (usualPRM D) L μ b hk h ht d e

theorem Lift.mild (l : Lift P F N L) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) :
    let u := physicalField N L μ b hk r
    represents P read (path u) u ∧ StageMild P μ k N (select L (intensity δ)) b γ u := by
  obtain ⟨R,hR,D,d,e⟩ := l
  have hc := usual_complete (together F rainHistory) R
  exact physical_mild (l:=ambient R) (π:=Prod.fst) (Q:=completedLaw R)
    (G:=SHEUnified.G20Desc.usual (together F rainHistory) R) (usualPRM D) L μ b hk r d e

theorem Lift.version (l : Lift P F N L) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (h : Admissible a γ) {X : Paths.Process Ω}
    (hx : Carries P X (physicalField N L μ b hk h.range)) (ht : 0 < t) :
    AEMeasurable (X t) P ∧ P.map (X t) =
      (Tight.sourceLaw δ).map (observation (Tight.madeDriver δ) L μ b hk h.range t) := by
  have he : X t =ᵐ[P] physicalPath N L μ b hk h.range t :=
    (hx.eq (l.carries μ b hk h.range)).mono fun _ hw => hw t
  have hr := l.marginal μ b hk h ht
  exact ⟨hr.1.congr he.symm,(Measure.map_congr he).trans hr.2⟩

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.lift_atomic
#print axioms SHEClosed.Actual.Passage.lift_atomic
#check @SHEClosed.Actual.Passage.lift_plane
#print axioms SHEClosed.Actual.Passage.lift_plane
#check @SHEClosed.Actual.Passage.lift_truncated
#print axioms SHEClosed.Actual.Passage.lift_truncated
#check @SHEClosed.Actual.Passage.Lift.carries
#print axioms SHEClosed.Actual.Passage.Lift.carries
#check @SHEClosed.Actual.Passage.Lift.marginal
#print axioms SHEClosed.Actual.Passage.Lift.marginal
#check @SHEClosed.Actual.Passage.Lift.mild
#print axioms SHEClosed.Actual.Passage.Lift.mild
#check @SHEClosed.Actual.Passage.Lift.version
#print axioms SHEClosed.Actual.Passage.Lift.version
