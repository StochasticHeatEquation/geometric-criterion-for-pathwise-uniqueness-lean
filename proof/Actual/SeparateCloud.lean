import Actual.DisjointCloud
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable {f : Point → ℝ} {s : Set Point}
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Window δ) (w : ι → ℝ) (B : κ → Window δ) (d : κ → ℝ)

theorem probe_union (z : Point) :
    probe (Sum.elim A B) (Sum.elim w d) z = probe A w z + probe B d z := by
  simp [probe,Fintype.sum_sum_type]

theorem testCount_union (ω : Cloud) :
    testCount (Sum.elim A B) (Sum.elim w d) ω = testCount A w ω + testCount B d ω := by
  simp [testCount,Fintype.sum_sum_type]

theorem cumulant_split (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    cumulant (intensity δ) (probe (Sum.elim A B) (Sum.elim w d)) =
      cumulant (intensity δ) (probe A w) + cumulant (intensity δ) (probe B d) := by
  unfold cumulant
  rw [← integral_add (probe_int A w) (probe_int B d)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [probe_union]
  by_cases hz : ∃ i, z ∈ (A i).carrier
  · obtain ⟨i,hi⟩ := hz
    have hn (j) : z ∉ (B j).carrier := disjoint_left.mp (h i j) hi
    simp [probe_zero B d hn,wave_zero]
  · push Not at hz
    simp [probe_zero A w hz,wave_zero]

theorem twin_transform (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    (∫ ω, wave (testCount A w ω + testCount B d ω) ∂cloudLaw δ) =
      Complex.exp (cumulant (intensity δ) (probe A w)) *
        Complex.exp (cumulant (intensity δ) (probe B d)) := by
  simp_rw [← testCount_union]
  rw [cloud_transform,cumulant_split _ _ _ _ h,Complex.exp_add]

theorem separate_vectors (h : ∀ i j, Disjoint (A i).carrier (B j).carrier) :
    IndepFun (readCloud A) (readCloud B) (cloudLaw δ) := by
  apply (indepFun_iff_charFunDual_prod (read_meas A).aemeasurable (read_meas B).aemeasurable).2
  intro L
  let U := L.comp (ContinuousLinearMap.inl ℝ (ι → ℝ) (κ → ℝ))
  let V := L.comp (ContinuousLinearMap.inr ℝ (ι → ℝ) (κ → ℝ))
  have he (ω : Cloud) : L (readCloud A ω,readCloud B ω) =
      testCount A (weights U) ω + testCount B (weights V) ω := by
    rw [← linear_count A U,← linear_count B V]
    change _ = L (readCloud A ω,0) + L (0,readCloud B ω)
    simp [← map_add]
  rw [char_cloud A,char_cloud B,char_wave ((read_meas A).prodMk (read_meas B))]
  simp_rw [he]
  exact twin_transform A (weights U) B (weights V) h

end SHEClosed.Actual.Tight
