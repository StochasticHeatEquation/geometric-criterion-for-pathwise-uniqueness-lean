import L14Increment.PastLimit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}


abbrev SamplePair (Q : ProbabilityMeasure Records) := NullMeasurableSpace Records (Q : Measure Records)
abbrev completion (Q : ProbabilityMeasure Records) : Measure (SamplePair Q) :=
  (Q : Measure Records).completion

def project (Q : ProbabilityMeasure Records) (z : SamplePair Q) : Records := z

instance sample_prob (Q : ProbabilityMeasure Records) : IsProbabilityMeasure (completion Q) :=
  ⟨measure_univ (μ:=(Q : Measure Records))⟩

theorem project_meas (Q : ProbabilityMeasure Records) : Measurable (project Q) :=
  (measurable_id.nullMeasurable (μ:=(Q : Measure Records))).measurable'

theorem project_map (Q : ProbabilityMeasure Records) :
    (completion Q).map (project Q) = Q := by
  ext s hs
  rw [Measure.map_apply (project_meas Q) hs]
  rfl

abbrev allPast (Q : ProbabilityMeasure Records) :=
  usual (completion Q) (Records.history (project_meas Q))

def Extract (R : Rows i hg ν δ) (Q : ProbabilityMeasure Records) (φ : ℕ → ℕ) : Prop :=
  StrictMono φ ∧
  TendstoInDistribution (fun n => R.record (φ n)) atTop (project Q)
    (fun _ => law i) (completion Q) ∧
  RawRealization (completion Q) (allPast Q) (Prod.fst ∘ project Q) ∧
  RawRealization (completion Q) (allPast Q) (Prod.snd ∘ project Q)

theorem Rows.extract (R : Rows i hg ν δ) : ∃ Q φ, Extract R Q φ := by
  obtain ⟨Q,φ,hφ,h⟩ := R.joint_subseq
  have lim : TendstoInDistribution (fun n => R.record (φ n)) atTop (project Q)
      (fun _ => law i) (completion Q) := by
    refine ⟨h.forall_aemeasurable,(project_meas Q).aemeasurable,?_⟩
    have e : ((completion Q).map (project Q)).toProbabilityMeasure =
        ((Q : Measure Records).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective ((project_map Q).trans Measure.map_id.symm)
    rw [e]
    exact h.tendsto
  exact ⟨Q,φ,hφ,lim,R.both (project_meas Q) lim⟩

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.project_map
#print axioms SHEUnified.L14Increment.Rows.extract
