import Actual.SeparateCloud
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable {f : Point → ℝ} {s : Set Point}
variable {I J : Type} (A : I → Window δ) (B : J → Window δ)

@[instance_reducible] def tallySigma : MeasurableSpace Cloud :=
  ⨆ i, MeasurableSpace.comap (tally (A i)) inferInstance

theorem tally_le : tallySigma A ≤ (inferInstance : MeasurableSpace Cloud) :=
  iSup_le fun i => (tally_meas (A i)).comap_le

theorem tally_at (i : I) : Measurable[tallySigma A] (tally (A i)) :=
  Measurable.of_comap_le (le_iSup (fun j => MeasurableSpace.comap (tally (A j)) inferInstance) i)

theorem tally_vector_le :
    tallySigma A ≤ MeasurableSpace.comap (readCloud A) inferInstance := by
  apply iSup_le
  intro i
  apply Measurable.comap_le
  have h : Measurable[MeasurableSpace.comap (readCloud A) inferInstance] (readCloud A) :=
    Measurable.of_comap_le le_rfl
  have he : as_real.invFun ∘ (fun ω => readCloud A ω i) = tally (A i) :=
    funext fun ω => as_real.leftInverse_invFun _
  rw [← he]
  exact as_real.measurable_invFun.comp ((measurable_pi_apply i).comp h)

theorem tally_all {G : MeasurableSpace Cloud} (hg : G ≤ MeasurableSpace.pi)
    (h : ∀ s : Finset I, Indep (tallySigma fun i : s => A i) G (cloudLaw δ)) :
    Indep (tallySigma A) G (cloudLaw δ) := by
  classical
  let M := fun s : Finset I => tallySigma fun i : s => A i
  have hm : Monotone M := by
    intro s t hst
    exact iSup_le fun i : s => (tally_at (fun j : t => A j) ⟨i,hst i.property⟩).comap_le
  refine indep_of_indep_of_le (indep_iSup_of_monotone h (fun _ => tally_le _) hg hm) ?_ le_rfl
  exact iSup_le fun i => le_iSup_of_le ({i} : Finset I)
    (tally_at (fun j : ({i} : Finset I) => A j) ⟨i,by simp⟩).comap_le

theorem tally_separate (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    Indep (tallySigma A) (tallySigma B) (cloudLaw δ) := by
  apply tally_all A (tally_le B)
  intro s
  apply Indep.symm
  apply tally_all B (tally_le _)
  intro t
  exact indep_of_indep_of_le (separate_vectors (fun i : s => A i) (fun j : t => B j)
    (fun i j => h i j)).symm (tally_vector_le _) (tally_vector_le _)

abbrev PastWindows (δ : Index) (t : ℝ≥0) :=
  {D : Window δ // ∀ p ∈ D.carrier, p.1 ≤ t}

def history (δ : Index) : Filtration ℝ≥0 (inferInstance : MeasurableSpace Cloud) where
  seq t := tallySigma (fun i : PastWindows δ t => i.val)
  mono' := by
    intro s t h
    exact iSup_le fun i : PastWindows δ s =>
      (tally_at (fun j : PastWindows δ t => j.val) ⟨i.val,fun p hp => (i.property p hp).trans h⟩).comap_le
  le' _ := tally_le _

/-- The independently scattered point measure with its entire observation history. -/
def uncompletedSource (δ : Index) : MarkedPRM δ (cloudLaw δ) (history δ) where
  N := rain
  eval := rain_meas
  count := tally
  measurable := tally_meas
  version := tally_version
  law := tally_law
  disjoint _ := tally_independent
  past t D h := tally_at (fun i : PastWindows δ t => i.val) ⟨D,h⟩
  future t := tally_separate (fun i : PastWindows δ t => i.val)
    (fun j : {D : Window δ // ∀ p ∈ D.carrier, t < p.1} => j.val) fun i j =>
      disjoint_left.mpr fun p hi hj => not_lt_of_ge (i.property p hi) (j.property p hj)

end SHEClosed.Actual.Tight
