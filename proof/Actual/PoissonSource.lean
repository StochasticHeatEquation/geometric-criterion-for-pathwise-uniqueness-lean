import Actual.CloudPast
import Actual.LiftDriver
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable {f : Point → ℝ} {s : Set Point}

abbrev Source (δ : Index) := NullMeasurableSpace Cloud (cloudLaw δ)
abbrev sourceLaw (δ : Index) : Measure (Source δ) := (cloudLaw δ).completion
def points (δ : Index) (x : Source δ) : Cloud := x

instance source_prob (δ : Index) : IsProbabilityMeasure (sourceLaw δ) :=
  ⟨measure_univ (μ:=cloudLaw δ)⟩

theorem points_meas (δ : Index) : Measurable (points δ) :=
  (measurable_id.nullMeasurable (μ:=cloudLaw δ)).measurable'

theorem points_preserving (δ : Index) : MeasurePreserving (points δ) (sourceLaw δ) (cloudLaw δ) := by
  refine ⟨points_meas δ,?_⟩
  ext s hs
  rw [Measure.map_apply (points_meas δ) hs]
  rfl

def recorded (δ : Index) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Source δ)) where
  seq t := ((history δ) t).comap (points δ)
  mono' _ _ h := MeasurableSpace.comap_mono ((history δ).mono h)
  le' t := (MeasurableSpace.comap_mono ((history δ).le t)).trans (points_meas δ).comap_le

theorem recorded_future (δ : Index) (t : ℝ≥0) :
    Indep (recorded δ t) ((futureCounts (uncompletedSource δ).count t).comap (points δ)) (sourceLaw δ) := by
  rw [Indep_iff]
  rintro _ _ ⟨s,hs,rfl⟩ ⟨u,hu,rfl⟩
  exact (Indep_iff _ _ _).mp ((uncompletedSource δ).future t) s u hs hu

abbrev sourceFiltration (δ : Index) := usual (sourceLaw δ) (recorded δ)

/-- A marked Poisson measure for the exact input intensity, including all
finite-intensity windows and joint independence after usual augmentation. -/
def madeDriver (δ : Index) : MarkedPRM δ (sourceLaw δ) (sourceFiltration δ) :=
  pull_driver (uncompletedSource δ) (points_preserving δ)
    (le_usual (P:=sourceLaw δ) (recorded δ))
    (right_future (uncompletedSource δ) (points_preserving δ) (recorded_future δ))

end SHEClosed.Actual.Tight
